module

public import Nancago.Lang.ComplexAnalysis.Ch02.S01_FormalPowerSeries

/-!
# Chapter II, §2. Convergent Power Series

*Lang, Complex Analysis, pp. 47–59.*

Formal power series (§1) are sequences of coefficients and nothing more. Now we ask when
$\sum a_n z^n$ adds up to a number. Lang first recalls series of complex numbers and
absolute convergence, then series of *functions* and uniform convergence (Theorems
2.1–2.3), and then turns to power series: they converge absolutely and uniformly on discs
(Theorem 2.4), inside a **radius of convergence** (Theorem 2.5), which the coefficients
determine through a lim sup (Theorem 2.6). The section ends with examples ($e^z$, $\sin$,
$\cos$, $n!$, the binomial series) and the ratio test.

**What this section needs from real analysis.** The completeness of $\mathbb R$ again,
through the three facts of [the prerequisites](../Prerequisites.html): Cauchy sequences
converge (for absolute convergence and Theorem 2.1), Bolzano–Weierstrass (for the lim
sup) and least upper bounds (for monotone sequences and the radius of convergence). For
three examples, Lang also takes a weak form of **Stirling's formula** from calculus; we add
it to the prerequisites, as he states it.

**Conventions.** Our sequences start at $0$, so the partial sum $s_n$ is
$z_0 + \cdots + z_{n-1}$ (Lang: $z_1 + \cdots + z_n$); this changes no limit. Lang's sup
norm $\lVert f\rVert_S$ is a least upper bound, but every statement in this section uses
it only through inequalities $\lVert f\rVert_S \le c$, so that inequality is what we
define (`SupLe`). Likewise the lim sup is a relation, `IsLimsup t A`, and the radius of
convergence is `HasRadius a r` (or `HasInfiniteRadius a`), in the style of `HasLimit` and
`HasDeriv` in Chapter I.

| Lang | here |
|---|---|
| $s_n = \sum_{k<n} z_k$ | `partialSum z n` |
| $\sum z_n = w$ (complex), $\sum c_n = a$ (real) | `SumsTo z w`, `RSumsTo c a` |
| $\sum z_n$ converges, converges absolutely | `Converges z`, `AbsConv z` |
| $\lVert f\rVert_S \le c$ | `SupLe S f c` |
| $f_n \to f$ uniformly on $S$ | `UnifConv F f S` |
| $\{f_n\}$ Cauchy for the sup norm on $S$ | `UnifCauchy F S` |
| $\sum f_n = f$ uniformly on $S$ | `SeriesUnifConv F f S` |
| $\sum a_n z^n$ converges absolutely | `AbsConvAt a z` |
| radius of convergence $r$, or $\infty$ | `HasRadius a r`, `HasInfiniteRadius a` |
| $t_n^{1/n}$ | `root n t` |
| $\limsup t_n = A$, or $\infty$ | `IsLimsup t A`, `UnboundedAbove t` |
-/

@[expose] public section

open scoped algebraMap Nat
open Finset

namespace Nancago.Lang.ComplexAnalysis.Ch02

open Ch01 LangComplex

/-! ## Appendix: real series

Facts about series of real numbers that Lang "recalls from calculus" (p. 48) or uses
without comment. Each rests on the completeness of $\mathbb R$ through `Reals.exists_lub`
or `Reals.cauchy_tendsto`. -/

/-- The **partial sum** $s_n = z_0 + z_1 + \cdots + z_{n-1}$ (p. 48), for complex or real
terms. -/
def partialSum {M : Type*} [AddCommMonoid M] (z : ℕ → M) (n : ℕ) : M := ∑ k ∈ range n, z k

/-- $\sum c_n = a$ for a real series: the partial sums tend to $a$. -/
def RSumsTo (c : ℕ → ℝ) (a : ℝ) : Prop := Reals.SeqTendsto (partialSum c) a

/-- The real series $\sum c_n$ **converges**. -/
def RConverges (c : ℕ → ℝ) : Prop := ∃ a, RSumsTo c a

/-- $s_{n+1} = s_n + z_n$. -/
theorem partialSum_succ {M : Type*} [AddCommMonoid M] (z : ℕ → M) (n : ℕ) :
    partialSum z (n + 1) = partialSum z n + z n :=
  sum_range_succ z n

/-- The partial sums of a series with terms $\ge 0$ increase. -/
theorem partialSum_mono {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {m n : ℕ} (h : m ≤ n) :
    partialSum c m ≤ partialSum c n :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h) fun k _ _ => hc k

/-- Partial sums of a series with terms $\ge 0$ are $\ge 0$. -/
theorem partialSum_nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (n : ℕ) : 0 ≤ partialSum c n :=
  sum_nonneg fun k _ => hc k

/-- **Monotone convergence.** An increasing sequence of reals that is bounded above
converges, to the least upper bound of its values. -/
theorem seqTendsto_of_monotone {x : ℕ → ℝ} (hx : Monotone x) {B : ℝ} (hB : ∀ n, x n ≤ B) :
    ∃ a, Reals.SeqTendsto x a ∧ ∀ n, x n ≤ a := by
  obtain ⟨a, hle, hlub⟩ := Reals.exists_lub (S := Set.range x) ⟨x 0, 0, rfl⟩
    ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
  refine ⟨a, fun ε hε => ?_, fun n => hle _ ⟨n, rfl⟩⟩
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hlub ε hε
  refine ⟨N, fun n hn => abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩
  · linarith only [hle _ ⟨n, rfl⟩, hε]
  · linarith only [hx hn, hN]

/-- A series of reals $c_n \ge 0$ whose partial sums are bounded converges (p. 48:
"we recall from calculus"), and its sum bounds the partial sums. -/
theorem rconverges_of_bdd {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {B : ℝ}
    (hB : ∀ n, partialSum c n ≤ B) : RConverges c := by
  obtain ⟨a, ha, -⟩ := seqTendsto_of_monotone (fun _ _ h => partialSum_mono hc h) hB
  exact ⟨a, ha⟩

/-- If $\sum c_n = a$ with $c_n \ge 0$, every partial sum is at most $a$: the partial sums
increase towards $a$. -/
theorem RSumsTo.partialSum_le {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {a : ℝ} (h : RSumsTo c a)
    (n : ℕ) : partialSum c n ≤ a := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := h (partialSum c n - a) (by linarith only [hlt])
  have h1 := partialSum_mono hc (le_max_left n N)
  have h2 := (abs_sub_lt_iff.mp (hN (max n N) (le_max_right n N))).1
  linarith only [h1, h2]

/-- The tails of a convergent series are small: given $\varepsilon$ there is $N$
with $s_n - s_m < \varepsilon$ for $n \ge m \ge N$ (indeed $\lvert s_n - s_m\rvert$ is
small: the partial sums form a Cauchy sequence). -/
theorem RConverges.tail_lt {c : ℕ → ℝ} (h : RConverges c) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ m, ∑ k ∈ Ico m n, c k < ε := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [sum_Ico_eq_sub _ hn]
  have h1 := (abs_sub_lt_iff.mp (hN n (hm.trans hn))).1
  have h2 := (abs_sub_lt_iff.mp (hN m hm)).2
  change partialSum c n - partialSum c m < ε
  linarith only [h1, h2]

/-- The terms of a convergent series tend to $0$, since $c_n = s_{n+1} - s_n$. -/
theorem RConverges.tendsto_zero {c : ℕ → ℝ} (h : RConverges c) :
    Reals.SeqTendsto c 0 := by
  obtain ⟨a, ha⟩ := h
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN (n + 1) (by omega)
  have h2 := hN n hn
  rw [partialSum_succ] at h1
  rw [sub_zero, abs_lt]
  constructor <;> linarith only [abs_lt.mp h1, abs_lt.mp h2]

/-- **The geometric series**: for $0 \le q < 1$ and $C \ge 0$, $\sum Cq^n$ converges.
Its partial sums are $C(1 - q^n)/(1 - q) \le C/(1 - q)$. -/
theorem rconverges_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {C : ℝ} (hC : 0 ≤ C) :
    RConverges (fun n => C * q ^ n) := by
  refine rconverges_of_bdd (fun n => by positivity) (B := C / (1 - q)) fun n => ?_
  have hgeom : partialSum (fun k => q ^ k) n = (q ^ n - 1) / (q - 1) :=
    geom_sum_eq hq1.ne n
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  change ∑ k ∈ range n, C * q ^ k ≤ C / (1 - q)
  rw [← mul_sum]
  change C * partialSum (fun k => q ^ k) n ≤ C / (1 - q)
  rw [hgeom, show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by
    rw [← neg_sub, ← neg_sub 1 q, neg_div_neg_eq]]
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by nlinarith only [hC, hqn]) (by linarith only [hq1])

/-! ## Series (pp. 47–49) -/

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-- $\sum z_n = w$ (p. 48): the partial sums tend to $w$, the **sum of the series**. -/
def SumsTo (z : ℕ → C) (w : C) : Prop := SeqLim (partialSum z) w

/-- The series $\sum z_n$ **converges** (p. 48) if it has a sum. -/
def Converges (z : ℕ → C) : Prop := ∃ w, SumsTo z w

/-- **The sum of two series** (p. 48): if $A = \sum \alpha_n$ and $B = \sum \beta_n$, then
$A + B = \sum(\alpha_n + \beta_n)$, because the partial sums add. -/
theorem SumsTo.add {α β : ℕ → C} {A B : C} (hA : SumsTo α A) (hB : SumsTo β B) :
    SumsTo (fun n => α n + β n) (A + B) := by
  have h : partialSum (fun n => α n + β n) = fun n => partialSum α n + partialSum β n :=
    funext fun n => sum_add_distrib
  unfold SumsTo
  rw [h]
  exact SeqLim.add hA hB

/-- A convergent sequence is bounded: beyond some $N$,
$\lvert z_n\rvert < \lvert w\rvert + 1$, and before $N$ there are finitely many terms. -/
theorem seqLim_bounded {z : ℕ → C} {w : C} (h : SeqLim z w) : ∃ B, ∀ n, cabs (z n) ≤ B := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  refine ⟨cabs w + 1 + ∑ k ∈ range N, cabs (z k), fun n => ?_⟩
  have hsum : 0 ≤ ∑ k ∈ range N, cabs (z k) := sum_nonneg fun k _ => cabs_nonneg _
  rcases lt_or_ge n N with hn | hn
  · have := single_le_sum (fun k _ => cabs_nonneg (z k)) (mem_range.mpr hn)
    linarith only [this, cabs_nonneg w]
  · have := cabs_le_cabs_sub_add (z n) w
    linarith only [this, hN n hn, hsum]

/-- Limits multiply: if $s_n \to A$ and $t_n \to B$ then $s_nt_n \to AB$, from
$s_nt_n - AB = s_n(t_n - B) + B(s_n - A)$ and a bound $\lvert s_n\rvert \le M$. -/
theorem seqLim_mul {s t : ℕ → C} {A B : C} (hs : SeqLim s A) (ht : SeqLim t B) :
    SeqLim (fun n => s n * t n) (A * B) := by
  intro ε hε
  obtain ⟨M, hM⟩ := seqLim_bounded hs
  have hM0 : 0 ≤ M := (cabs_nonneg _).trans (hM 0)
  have hε' : 0 < ε / (2 * (M + cabs B + 1)) := by
    have := cabs_nonneg B
    positivity
  obtain ⟨N₁, hN₁⟩ := hs _ hε'
  obtain ⟨N₂, hN₂⟩ := ht _ hε'
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hsplit : s n * t n - A * B = s n * (t n - B) + B * (s n - A) := by ring
  have h1 := hN₁ n (le_of_max_le_left hn)
  have h2 := hN₂ n (le_of_max_le_right hn)
  have hB := cabs_nonneg B
  have key : cabs (s n) * cabs (t n - B) + cabs B * cabs (s n - A)
      ≤ (M + cabs B) * (ε / (2 * (M + cabs B + 1))) := by
    have := cabs_nonneg (t n - B)
    have := cabs_nonneg (s n - A)
    nlinarith only [hM n, h1.le, h2.le, hB, hM0, this, ‹0 ≤ cabs (t n - B)›]
  have hlt : (M + cabs B) * (ε / (2 * (M + cabs B + 1))) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith only [hε, hM0, hB]
  calc cabs (s n * t n - A * B) = cabs (s n * (t n - B) + B * (s n - A)) := by rw [hsplit]
    _ ≤ cabs (s n * (t n - B)) + cabs (B * (s n - A)) := triangle _ _
    _ = cabs (s n) * cabs (t n - B) + cabs B * cabs (s n - A) := by rw [cabs_mul, cabs_mul]
    _ < ε := key.trans_lt hlt

/-- **The product of two series** (p. 48): if $A = \sum \alpha_n$ and $B = \sum \beta_n$,
with partial sums $s_n$ and $t_n$, then $AB = \lim s_nt_n$. -/
theorem SumsTo.mul {α β : ℕ → C} {A B : C} (hA : SumsTo α A) (hB : SumsTo β B) :
    SeqLim (fun n => partialSum α n * partialSum β n) (A * B) :=
  seqLim_mul hA hB

/-- The series $\sum \alpha_n$ **converges absolutely** (p. 48) if the real series
$\sum \lvert\alpha_n\rvert$ converges. -/
def AbsConv (α : ℕ → C) : Prop := RConverges (fun n => cabs (α n))

/-- **Absolute convergence implies convergence** (pp. 48–49). For $m \le n$,
$$\lvert s_n - s_m\rvert = \lvert\alpha_m + \cdots + \alpha_{n-1}\rvert
\le \sum_{k=m}^{n-1} \lvert\alpha_k\rvert,$$
which is small for $m, n$ large, because $\sum\lvert\alpha_k\rvert$ converges. So the
partial sums form a Cauchy sequence, and converge (I §4). -/
theorem AbsConv.converges {α : ℕ → C} (h : AbsConv α) : Converges α := by
  have hdiff : ∀ m n, m ≤ n → cabs (partialSum α n - partialSum α m) ≤
      ∑ k ∈ Ico m n, cabs (α k) := fun m n hmn => by
    unfold partialSum
    rw [← sum_Ico_eq_sub _ hmn]
    exact triangle_sum _ _
  apply IsCauchySeq.exists_seqLim
  intro ε hε
  obtain ⟨N, hN⟩ := RConverges.tail_lt h hε
  refine ⟨N, fun m hm n hn => ?_⟩
  rcases le_total m n with hmn | hnm
  · rw [cabs_sub_comm]
    exact (hdiff m n hmn).trans_lt (hN m hm n hmn)
  · exact (hdiff n m hnm).trans_lt (hN n hn m hnm)

/-- **The usual test for convergence** (p. 49): if $\sum c_n$ is a convergent series of
reals $\ge 0$ and $0 \le b_n \le c_n$, then $\sum b_n$ converges, since its partial sums are
bounded by $\sum c_n$. We allow finitely many exceptions, $n < N$, which Lang uses
later ("for all but a finite number of $n$"): they add a constant to the bound. -/
theorem rconverges_of_le {b c : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n)
    (h : RConverges c) {N : ℕ} (hbc : ∀ n ≥ N, b n ≤ c n) : RConverges b := by
  obtain ⟨a, ha⟩ := h
  refine rconverges_of_bdd hb (B := partialSum b N + a) fun n => ?_
  rcases le_total n N with hn | hn
  · linarith only [partialSum_mono hb hn, ha.partialSum_le hc n, partialSum_nonneg hc n]
  · have hsplit : partialSum b n = partialSum b N + ∑ k ∈ Ico N n, b k :=
      (sum_range_add_sum_Ico b hn).symm
    have hle : ∑ k ∈ Ico N n, b k ≤ ∑ k ∈ Ico N n, c k :=
      sum_le_sum fun k hk => hbc k (mem_Ico.mp hk).1
    have hc' : ∑ k ∈ Ico N n, c k ≤ partialSum c n :=
      sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_range.mpr (mem_Ico.mp hk).2) fun k _ _ => hc k
    linarith only [hsplit, hle, hc', ha.partialSum_le hc n]

/-- The usual test for complex series (p. 49): if $\sum c_n$ converges, with
$c_n \ge 0$, and $\lvert\alpha_n\rvert \le c_n$ (for all $n \ge N$), then
$\sum \alpha_n$ converges absolutely. -/
theorem absConv_of_le {α : ℕ → C} {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (h : RConverges c)
    {N : ℕ} (hαc : ∀ n ≥ N, cabs (α n) ≤ c n) : AbsConv α :=
  rconverges_of_le (fun _ => cabs_nonneg _) hc h hαc

/-! Lang then assumes two standard facts about absolutely convergent series, with the
proof omitted: (i) rearranging the terms does not change the sum, and (ii) the order of
summation of an absolutely convergent double series can be interchanged. They are not used
in this section; we state and prove them where they are first needed (§3). -/

/-! ## Uniform convergence (pp. 49–51)

"We shall now consider series of functions, and deal with questions of uniformity." -/

/-- $\lVert f\rVert_S \le c$ (p. 50): $\lvert f(z)\rvert \le c$ for all $z \in S$. Lang's
**sup norm** $\lVert f\rVert_S = \sup_{z \in S} \lvert f(z)\rvert$ is the least such $c$
(it exists when $f$ is bounded on $S$). Every use of the sup norm in this section is an
inequality $\lVert f\rVert_S \le c$, so this is the notion we define. -/
def SupLe (S : Set C) (f : C → C) (c : ℝ) : Prop := ∀ z ∈ S, cabs (f z) ≤ c

/-- **The sup norm is a norm**, first part:
$\lVert f + g\rVert \le \lVert f\rVert + \lVert g\rVert$ (p. 50). -/
theorem SupLe.add {S : Set C} {f g : C → C} {a b : ℝ} (hf : SupLe S f a) (hg : SupLe S g b) :
    SupLe S (fun z => f z + g z) (a + b) := fun z hz =>
  (triangle _ _).trans (add_le_add (hf z hz) (hg z hz))

/-- **The sup norm is a norm**, second part:
$\lVert cf\rVert = \lvert c\rvert\lVert f\rVert$. -/
theorem SupLe.const_mul {S : Set C} {f : C → C} {a : ℝ} (hf : SupLe S f a) (c : C) :
    SupLe S (fun z => c * f z) (cabs c * a) := fun z hz => by
  rw [cabs_mul]
  exact mul_le_mul_of_nonneg_left (hf z hz) (cabs_nonneg c)

/-- **The sup norm is a norm**, third part: $\lVert f\rVert = 0$ if and only if $f = 0$
(on $S$). -/
theorem supLe_zero_iff {S : Set C} {f : C → C} : SupLe S f 0 ↔ ∀ z ∈ S, f z = 0 := by
  constructor
  · intro h z hz
    exact eq_zero_of_cabs_eq_zero (le_antisymm (h z hz) (cabs_nonneg _))
  · intro h z hz
    rw [h z hz, cabs_zero]

/-- $f_n \to f$ **uniformly on $S$** (p. 50): given $\varepsilon$ there is $N$ with
$\lVert f - f_n\rVert_S \le \varepsilon$ for $n \ge N$. (Lang writes $< \varepsilon$; as
$\varepsilon$ is arbitrary, it makes no difference.) -/
def UnifConv (F : ℕ → C → C) (f : C → C) (S : Set C) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, SupLe S (fun z => f z - F n z) ε

/-- $\{f_n\}$ is **Cauchy for the sup norm** on $S$ (p. 50): given $\varepsilon$ there is
$N$ with $\lVert f_n - f_m\rVert_S \le \varepsilon$ for $m, n \ge N$. -/
def UnifCauchy (F : ℕ → C → C) (S : Set C) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, SupLe S (fun z => F n z - F m z) ε

/-- A uniform limit is in particular a pointwise limit: $f_n(z) \to f(z)$ for each
$z \in S$. -/
theorem UnifConv.seqLim {F : ℕ → C → C} {f : C → C} {S : Set C} (h : UnifConv F f S)
    {z : C} (hz : z ∈ S) : SeqLim (fun n => F n z) (f z) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [cabs_sub_comm]
  linarith only [hN n hn z hz, hε]

/-- **Theorem 2.1** (p. 50). If a sequence $\{f_n\}$ of functions on $S$ is Cauchy for
the sup norm, then it converges uniformly.

For each $z \in S$, $\lvert f_n(z) - f_m(z)\rvert \le \lVert f_n - f_m\rVert$, so
$\{f_n(z)\}$ is a Cauchy sequence of complex numbers and has a limit $f(z)$ (I §4). Given
$\varepsilon$, take $N$ with $\lVert f_n - f_m\rVert \le \varepsilon$ for $m, n \ge N$.
For $n \ge N$ and $z \in S$, choose $m \ge N$, depending on $z$, with
$\lvert f(z) - f_m(z)\rvert < \varepsilon$; then
$$\lvert f(z) - f_n(z)\rvert \le \lvert f(z) - f_m(z)\rvert + \lvert f_m(z) - f_n(z)\rvert
< 2\varepsilon.$$
This holds for every $z$, so $\lVert f - f_n\rVert \le 2\varepsilon$. (Outside $S$ we set
$f = 0$; only values on $S$ matter.) -/
theorem unifConv_of_unifCauchy {F : ℕ → C → C} {S : Set C} (h : UnifCauchy F S) :
    ∃ f, UnifConv F f S := by
  have hpt : ∀ z ∈ S, ∃ w, SeqLim (fun n => F n z) w := fun z hz =>
    IsCauchySeq.exists_seqLim fun ε hε => by
      obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
      exact ⟨N, fun m hm n hn => by linarith only [hN n hn m hm z hz, hε]⟩
  classical
  let f : C → C := fun z => if hz : z ∈ S then (hpt z hz).choose else 0
  refine ⟨f, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn z hz => ?_⟩
  have hfz : SeqLim (fun n => F n z) (f z) := by
    simp only [f, hz, ↓reduceDIte]
    exact (hpt z hz).choose_spec
  obtain ⟨M, hM⟩ := hfz (ε / 2) (half_pos hε)
  have h1 := hM (max N M) (le_max_right N M)
  have h2 := hN n hn (max N M) (le_max_left N M) z hz
  have hsplit : f z - F n z = (F (max N M) z - f z) * (-1) + (F (max N M) z - F n z) := by
    ring
  calc cabs (f z - F n z)
      ≤ cabs ((F (max N M) z - f z) * (-1)) + cabs (F (max N M) z - F n z) := by
        rw [hsplit]; exact triangle _ _
    _ = cabs (F (max N M) z - f z) + cabs (F (max N M) z - F n z) := by
        rw [cabs_mul, cabs_neg, cabs_one, mul_one]
    _ ≤ ε := by linarith only [h1, h2]

/-- **Remark** (p. 51): if the functions $f_n$ are bounded and converge uniformly to $f$,
then $f$ is bounded: $\lVert f\rVert \le \lVert f - f_N\rVert + \lVert f_N\rVert$. -/
theorem UnifConv.bounded {F : ℕ → C → C} {f : C → C} {S : Set C} (h : UnifConv F f S)
    (hF : ∀ n, ∃ B, SupLe S (F n) B) : ∃ B, SupLe S f B := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  obtain ⟨B, hB⟩ := hF N
  refine ⟨1 + B, fun z hz => ?_⟩
  have := cabs_le_cabs_sub_add (f z) (F N z)
  linarith only [this, hN N le_rfl z hz, hB z hz]

/-- The partial sums $s_n(z) = f_0(z) + \cdots + f_{n-1}(z)$ of a series of functions. -/
def partialSumFn (F : ℕ → C → C) (n : ℕ) (z : C) : C := partialSum (fun k => F k z) n

/-- The series $\sum f_n$ **converges uniformly** to $f$ on $S$ (p. 51) if its partial
sums do. -/
def SeriesUnifConv (F : ℕ → C → C) (f : C → C) (S : Set C) : Prop :=
  UnifConv (partialSumFn F) f S

/-- **Theorem 2.2** (p. 51), the **comparison test**. Let $c_n \ge 0$ with $\sum c_n$
convergent, and let $\{f_n\}$ be functions on $S$ with $\lVert f_n\rVert \le c_n$. Then
$\sum f_n$ converges uniformly and absolutely on $S$.

For $m \le n$,
$\lVert s_n - s_m\rVert \le \sum_{k=m}^{n-1} \lVert f_k\rVert \le \sum_{k=m}^{n-1} c_k$, which is
small for $m$ large: the partial sums are Cauchy for the
sup norm, so converge uniformly (Theorem 2.1). At each $z$, $\lvert f_n(z)\rvert \le c_n$,
so the convergence is absolute (the usual test). -/
theorem comparison_test {F : ℕ → C → C} {S : Set C} {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hconv : RConverges c) (hF : ∀ n, SupLe S (F n) (c n)) :
    (∃ f, SeriesUnifConv F f S) ∧ ∀ z ∈ S, AbsConv (fun n => F n z) := by
  have hdiff : ∀ m n, m ≤ n → SupLe S (fun z => partialSumFn F n z - partialSumFn F m z)
      (∑ k ∈ Ico m n, c k) := fun m n hmn z hz => by
    change cabs (∑ k ∈ range n, F k z - ∑ k ∈ range m, F k z) ≤ _
    rw [← sum_Ico_eq_sub _ hmn]
    exact (triangle_sum _ _).trans (sum_le_sum fun k _ => hF k z hz)
  refine ⟨unifConv_of_unifCauchy fun ε hε => ?_, fun z hz => absConv_of_le hc hconv
    (N := 0) fun n _ => hF n z hz⟩
  obtain ⟨N, hN⟩ := RConverges.tail_lt hconv hε
  refine ⟨N, fun m hm n hn z hz => ?_⟩
  rcases le_total m n with hmn | hnm
  · exact (hdiff m n hmn z hz).trans (hN m hm n hmn).le
  · have := hdiff n m hnm z hz
    rw [cabs_sub_comm] at this
    exact this.trans (hN n hn m hnm).le

/-- **Theorem 2.3** (p. 51). Let $\{f_n\}$ be continuous functions on $S$, converging
uniformly to $f$. Then $f$ is continuous.

Let $\alpha \in S$. Choose $n$ with $\lVert f - f_n\rVert < \varepsilon$, then, by the
continuity of $f_n$ at $\alpha$, a $\delta$ with
$\lvert f_n(z) - f_n(\alpha)\rvert < \varepsilon$ for $\lvert z - \alpha\rvert < \delta$. Then
$$\lvert f(z) - f(\alpha)\rvert \le \lvert f(z) - f_n(z)\rvert + \lvert f_n(z) -
f_n(\alpha)\rvert + \lvert f_n(\alpha) - f(\alpha)\rvert < 3\varepsilon.$$ -/
theorem UnifConv.continuousOn {F : ℕ → C → C} {f : C → C} {S : Set C} (h : UnifConv F f S)
    (hF : ∀ n, ContinuousOn' (F n) S) : ContinuousOn' f S := by
  intro α hα ε hε
  obtain ⟨N, hN⟩ := h (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hFδ⟩ := hF N α hα (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun z hz hzα => ?_⟩
  have h1 := hN N le_rfl z hz
  have h2 := hFδ z hz hzα
  have h3 := hN N le_rfl α hα
  have hsplit : f z - f α = (f z - F N z) + (F N z - F N α) + (F N α - f α) := by ring
  calc cabs (f z - f α)
      ≤ cabs (f z - F N z) + cabs (F N z - F N α) + cabs (F N α - f α) := by
        rw [hsplit]
        exact (triangle _ _).trans (add_le_add_left (triangle _ _) _) |>.trans_eq
          (by ring)
    _ < ε := by
        rw [cabs_sub_comm (F N α)]
        linarith only [h1, h2, h3]

/-! ## Power series (pp. 52–53)

"We now consider the power series, where the functions $f_n$ are $f_n(z) = a_nz^n$." -/

/-- The power series $\sum a_nz^n$ **converges absolutely** at $z$. -/
def AbsConvAt (a : ℕ → C) (z : C) : Prop := AbsConv (fun n => a n * z ^ n)

/-- $\lvert a_nz^n\rvert = \lvert a_n\rvert\,\lvert z\rvert^n$. -/
theorem cabs_term (a : ℕ → C) (z : C) (n : ℕ) : cabs (a n * z ^ n) = cabs (a n) * cabs z ^ n := by
  rw [cabs_mul, cabs_pow]

/-- **Theorem 2.4** (p. 52). Let $r > 0$ be such that $\sum \lvert a_n\rvert r^n$
converges. Then $\sum a_nz^n$ converges absolutely and uniformly for $\lvert z\rvert \le r$.

A special case of the comparison test: on the closed disc,
$\lVert a_nz^n\rVert \le \lvert a_n\rvert r^n$. -/
theorem powerSeries_unifConv {a : ℕ → C} {r : ℝ} (hr : 0 < r)
    (hconv : RConverges (fun n => cabs (a n) * r ^ n)) :
    (∃ f, SeriesUnifConv (fun n z => a n * z ^ n) f (closedDisc 0 r)) ∧
      ∀ z ∈ closedDisc 0 r, AbsConvAt a z := by
  have hbound : ∀ n, SupLe (closedDisc 0 r) (fun z => a n * z ^ n) (cabs (a n) * r ^ n) :=
    fun n z hz => by
      have hz' : cabs z ≤ r := by
        have hz : cabs (z - 0) ≤ r := hz
        rwa [sub_zero] at hz
      rw [cabs_term]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cabs_nonneg z) hz' n)
        (cabs_nonneg _)
  exact comparison_test (fun n => mul_nonneg (cabs_nonneg _) (pow_nonneg hr.le n))
    hconv hbound

/-- The coefficients $1/n!$ of $\exp(z) = \sum z^n/n!$. -/
noncomputable def expCoeff (n : ℕ) : C := (((n ! : ℝ))⁻¹ : ℝ)

/-- $\lvert 1/n!\rvert = 1/n!$. -/
theorem cabs_expCoeff (n : ℕ) : cabs (expCoeff n : C) = (n ! : ℝ)⁻¹ := by
  rw [expCoeff, cabs_ofReal, abs_of_pos (by positivity)]

/-- **Example: $\sum r^n/n!$ converges** (p. 52), for every $r \ge 0$. With
$c_n = r^n/n!$,
$$\frac{c_{n+1}}{c_n} = \frac{r}{n+1} \le \frac12 \quad\text{for } n \ge 2r,$$
so from some $n_0$ on, $c_n \le C/2^n$ with $C = 2^{n_0}c_{n_0}$: compare with the
geometric series. -/
theorem rconverges_exp {r : ℝ} (hr : 0 ≤ r) : RConverges (fun n => (n ! : ℝ)⁻¹ * r ^ n) := by
  set c : ℕ → ℝ := fun n => (n ! : ℝ)⁻¹ * r ^ n with hc_def
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  have hstep : ∀ n, c (n + 1) = c n * (r / (n + 1)) := fun n => by
    simp only [hc_def, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
    push_cast
    ring
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * r)
  have hhalf : ∀ n ≥ n₀, c (n + 1) ≤ c n / 2 := fun n hn => by
    have hn' : 2 * r ≤ n := hn₀.trans (by exact_mod_cast hn)
    have hratio : r / (n + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hn']
    calc c (n + 1) = c n * (r / (n + 1)) := hstep n
      _ ≤ c n * (1 / 2) := mul_le_mul_of_nonneg_left hratio (hc0 n)
      _ = c n / 2 := by ring
  have hgeom : ∀ n ≥ n₀, c n ≤ (c n₀ * 2 ^ n₀) * (1 / 2) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [one_div_pow, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
    | succ n hn ih =>
      calc c (n + 1) ≤ c n / 2 := hhalf n hn
        _ ≤ (c n₀ * 2 ^ n₀) * (1 / 2) ^ n / 2 := by gcongr
        _ = (c n₀ * 2 ^ n₀) * (1 / 2) ^ (n + 1) := by ring
  exact rconverges_of_le hc0 (fun n => by positivity)
    (rconverges_geom (by norm_num) (by norm_num) (by positivity)) hgeom

/-- **Example: the exponential series** (p. 52). For any $r > 0$, $\sum z^n/n!$ converges
absolutely and uniformly for $\lvert z\rvert \le r$ (Theorem 2.4 with the example
above). -/
theorem exp_unifConv {r : ℝ} (hr : 0 < r) :
    (∃ f, SeriesUnifConv (fun n z => expCoeff n * z ^ n) f (closedDisc (0 : C) r)) ∧
      ∀ z ∈ closedDisc (0 : C) r, AbsConvAt expCoeff z := by
  apply powerSeries_unifConv hr
  simp only [cabs_expCoeff]
  exact rconverges_exp hr.le

/-! Lang then says that the series "therefore defines a continuous function for all values
of $z$". To speak of *the* function we need the sum as a value. -/

/-- **The sum** $\sum z_n$ of a convergent series. Like Mathlib's `tsum`, it is defined for
every series and is $0$ (a "junk value") when the series does not converge; the theorems
only use it for convergent series. -/
noncomputable def seriesSum (z : ℕ → C) : C := by
  classical exact if h : Converges z then h.choose else 0

/-- If $\sum z_n = w$, then the sum is $w$: limits are unique (I §4). -/
theorem SumsTo.seriesSum_eq {z : ℕ → C} {w : C} (h : SumsTo z w) : seriesSum z = w := by
  have hc : Converges z := ⟨w, h⟩
  simp only [seriesSum, hc, ↓reduceDIte]
  exact SeqLim.unique hc.choose_spec h

/-- The function $z \mapsto \sum a_nz^n$ defined by a power series. -/
noncomputable def psFun (a : ℕ → C) (z : C) : C := seriesSum (fun n => a n * z ^ n)

/-- Powers are continuous: $z^k \to \alpha^k$ as $z \to \alpha$, by the product rule for
limits (I §5). -/
theorem hasLimit_pow (S : Set C) (α : C) (k : ℕ) : HasLimit (fun z => z ^ k) S α (α ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact HasLimit.const S α 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul (HasLimit.id S α)

/-- The partial sums $\sum_{k<n} a_kz^k$ of a power series are polynomials, hence
continuous. -/
theorem continuousOn_partialSumFn (a : ℕ → C) (S : Set C) (n : ℕ) :
    ContinuousOn' (partialSumFn (fun n z => a n * z ^ n) n) S := by
  intro α _
  induction n with
  | zero =>
    have h0 : partialSumFn (fun n z => a n * z ^ n) 0 = fun _ => 0 := rfl
    rw [h0]
    exact HasLimit.const S α 0
  | succ n ih =>
    have hs : partialSumFn (fun n z => a n * z ^ n) (n + 1) =
        fun z => partialSumFn (fun n z => a n * z ^ n) n z + a n * z ^ n :=
      funext fun z => partialSum_succ _ n
    rw [ContinuousAt', hs]
    exact ih.add ((HasLimit.const S α (a n)).mul (hasLimit_pow S α n))

/-- **A power series that converges absolutely for all $z$ is continuous** (p. 53). At
$\alpha$, take $r = \lvert\alpha\rvert + 1$: on the disc $\lvert z\rvert \le r$ the
partial sums are continuous and converge uniformly (Theorem 2.4), so the sum is
continuous there (Theorem 2.3), and the disc contains every $z$ within $1$ of $\alpha$. -/
theorem continuousOn_psFun {a : ℕ → C}
    (h : ∀ r > 0, RConverges (fun n => cabs (a n) * r ^ n)) :
    ContinuousOn' (psFun a) Set.univ := by
  intro α _ ε hε
  set r := cabs α + 1 with hr_def
  have hr : 0 < r := by have := cabs_nonneg α; linarith only [this]
  obtain ⟨⟨f, hf⟩, -⟩ := powerSeries_unifConv hr (h r hr)
  have hfeq : ∀ z ∈ closedDisc 0 r, psFun a z = f z := fun z hz =>
    SumsTo.seriesSum_eq (hf.seqLim hz)
  have hcont := hf.continuousOn (continuousOn_partialSumFn a _)
  have hα : α ∈ closedDisc 0 r := by
    change cabs (α - 0) ≤ r
    rw [sub_zero]
    linarith only
  obtain ⟨δ, hδ, hfδ⟩ := hcont α hα ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun z _ hz => ?_⟩
  have hzr : z ∈ closedDisc 0 r := by
    change cabs (z - 0) ≤ r
    rw [sub_zero]
    have := cabs_le_cabs_sub_add z α
    linarith only [this, hz.trans_le (min_le_right δ 1)]
  rw [hfeq z hzr, hfeq α hα]
  exact hfδ z hzr (hz.trans_le (min_le_left δ 1))

/-- **Example: $\exp$ is continuous** (p. 53): "the series $\exp(z) = \sum z^n/n!$
therefore defines a continuous function for all values of $z$." -/
theorem continuous_exp : ContinuousOn' (psFun (expCoeff : ℕ → C)) Set.univ :=
  continuousOn_psFun fun r hr => by
    simp only [cabs_expCoeff]
    exact rconverges_exp hr.le

/-- The coefficients of $\sin z = z - z^3/3! + z^5/5! - \cdots$: $(-1)^k/n!$ at
$n = 2k + 1$, and $0$ at even $n$. -/
noncomputable def sinCoeff (n : ℕ) : C :=
  if Even n then 0 else (((-1) ^ (n / 2) * (n ! : ℝ)⁻¹ : ℝ) : C)

/-- The coefficients of $\cos z = 1 - z^2/2! + z^4/4! - \cdots$: $(-1)^k/n!$ at $n = 2k$,
and $0$ at odd $n$. -/
noncomputable def cosCoeff (n : ℕ) : C :=
  if Even n then (((-1) ^ (n / 2) * (n ! : ℝ)⁻¹ : ℝ) : C) else 0

/-- $\lvert \pm 1/n!\rvert = 1/n!$. -/
theorem cabs_sign_inv_factorial (n : ℕ) :
    cabs (((-1) ^ (n / 2) * (n ! : ℝ)⁻¹ : ℝ) : C) = (n ! : ℝ)⁻¹ := by
  rw [cabs_ofReal, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity)]

/-- The coefficients of $\sin$ and $\cos$ are at most those of $\exp$ in absolute value,
so their series converge wherever $\exp$'s does (the usual test). -/
theorem rconverges_of_le_expCoeff {a : ℕ → C} (ha : ∀ n, cabs (a n) ≤ (n ! : ℝ)⁻¹) {r : ℝ}
    (hr : 0 < r) : RConverges (fun n => cabs (a n) * r ^ n) :=
  rconverges_of_le (fun n => by have := cabs_nonneg (a n); positivity)
    (fun n => by positivity) (rconverges_exp hr.le) (N := 0)
    fun n _ => mul_le_mul_of_nonneg_right (ha n) (by positivity)

/-- **Example: $\sin$ and $\cos$** (p. 53). Their series converge absolutely and uniformly
for $\lvert z\rvert \le r$, for every $r > 0$, and define continuous functions on all of
$\mathbb C$, "extensions of the sine and cosine functions to the complex numbers". -/
theorem sin_cos_unifConv {r : ℝ} (hr : 0 < r) :
    ((∃ f, SeriesUnifConv (fun n z => sinCoeff n * z ^ n) f (closedDisc (0 : C) r)) ∧
      ∀ z ∈ closedDisc (0 : C) r, AbsConvAt sinCoeff z) ∧
    ((∃ f, SeriesUnifConv (fun n z => cosCoeff n * z ^ n) f (closedDisc (0 : C) r)) ∧
      ∀ z ∈ closedDisc (0 : C) r, AbsConvAt cosCoeff z) := by
  have hsin : ∀ n, cabs (sinCoeff n : C) ≤ (n ! : ℝ)⁻¹ := fun n => by
    unfold sinCoeff
    split_ifs
    · rw [cabs_zero]; positivity
    · rw [cabs_sign_inv_factorial]
  have hcos : ∀ n, cabs (cosCoeff n : C) ≤ (n ! : ℝ)⁻¹ := fun n => by
    unfold cosCoeff
    split_ifs
    · rw [cabs_sign_inv_factorial]
    · rw [cabs_zero]; positivity
  exact ⟨powerSeries_unifConv hr (rconverges_of_le_expCoeff hsin hr),
    powerSeries_unifConv hr (rconverges_of_le_expCoeff hcos hr)⟩

/-! ## The radius of convergence (pp. 53–54) -/

/-- Whether $\sum a_nz^n$ converges absolutely depends only on $\lvert z\rvert$: it means
that $\sum \lvert a_n\rvert\,\lvert z\rvert^n$ converges. -/
theorem absConvAt_iff (a : ℕ → C) (z : C) :
    AbsConvAt a z ↔ RConverges (fun n => cabs (a n) * cabs z ^ n) := by
  unfold AbsConvAt AbsConv
  simp only [cabs_term]

/-- If $\sum a_nw^n$ converges absolutely and $\lvert z\rvert \le \lvert w\rvert$, so does
$\sum a_nz^n$ (the usual test). -/
theorem AbsConvAt.mono {a : ℕ → C} {z w : C} (hw : AbsConvAt a w) (h : cabs z ≤ cabs w) :
    AbsConvAt a z :=
  absConv_of_le (fun n => mul_nonneg (cabs_nonneg _) (pow_nonneg (cabs_nonneg w) n))
    ((absConvAt_iff a w).mp hw) (N := 0) fun n _ => by
      rw [cabs_term]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cabs_nonneg z) h n) (cabs_nonneg _)

/-- Every power series converges absolutely at $z = 0$: all terms after the first are
$0$. -/
theorem absConvAt_zero (a : ℕ → C) : AbsConvAt a 0 :=
  absConv_of_le (c := fun n => 0 * 0 ^ n) (fun n => by positivity)
    (rconverges_geom le_rfl one_pos le_rfl) (N := 1) fun n hn => by
      rw [zero_pow (by omega), mul_zero, cabs_zero, zero_mul]

/-- For real $s \ge 0$, $\lvert s\rvert = s$ in $\mathbb C$. -/
theorem cabs_ofReal_of_nonneg {s : ℝ} (hs : 0 ≤ s) : cabs (s : C) = s := by
  rw [cabs_ofReal, abs_of_nonneg hs]

/-- **Radius of convergence** $r$ (p. 53): the series converges absolutely for
$\lvert z\rvert < r$ and does not converge absolutely for $\lvert z\rvert > r$. -/
def HasRadius (a : ℕ → C) (r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ z, cabs z < r → AbsConvAt a z) ∧ ∀ z, r < cabs z → ¬ AbsConvAt a z

/-- **Radius of convergence infinity** (p. 53): the series converges absolutely for all
$z$. -/
def HasInfiniteRadius (a : ℕ → C) : Prop := ∀ z, AbsConvAt a z

/-- **Theorem 2.5** (p. 53). If $\sum a_nz^n$ does not converge absolutely for all $z$,
there is a number $r$ such that it converges absolutely for $\lvert z\rvert < r$ and does
not converge absolutely for $\lvert z\rvert > r$.

Let $r$ be the least upper bound of the numbers $s \ge 0$ such that
$\sum \lvert a_n\rvert s^n$ converges. (They are bounded: otherwise the series would
converge absolutely everywhere, by the comparison test.) Then
$\sum \lvert a_n\rvert\,\lvert z\rvert^n$ diverges if $\lvert z\rvert > r$, and converges
if $\lvert z\rvert < r$ by the comparison test. -/
theorem exists_radius (a : ℕ → C) (h : ¬ HasInfiniteRadius a) : ∃ r, HasRadius a r := by
  set T : Set ℝ := {s | 0 ≤ s ∧ RConverges (fun n => cabs (a n) * s ^ n)} with hT
  have hmem : ∀ z, AbsConvAt a z ↔ cabs z ∈ T := fun z =>
    ⟨fun hz => ⟨cabs_nonneg z, (absConvAt_iff a z).mp hz⟩,
      fun hz => (absConvAt_iff a z).mpr hz.2⟩
  have hreal : ∀ s ∈ T, AbsConvAt a (s : C) := fun s hs =>
    (hmem _).mpr (by rw [cabs_ofReal_of_nonneg hs.1]; exact hs)
  have h0 : (0 : ℝ) ∈ T := by
    have := (hmem 0).mp (absConvAt_zero a)
    rwa [cabs_zero] at this
  have hbdd : ∃ B, ∀ s ∈ T, s ≤ B := by
    by_contra hnb
    push Not at hnb
    apply h
    intro z
    obtain ⟨s, hs, hzs⟩ := hnb (cabs z)
    exact (hreal s hs).mono (by rw [cabs_ofReal_of_nonneg hs.1]; exact hzs.le)
  obtain ⟨r, hle, hlub⟩ := Reals.exists_lub ⟨0, h0⟩ hbdd
  refine ⟨r, hle 0 h0, fun z hz => ?_, fun z hz hconv => ?_⟩
  · obtain ⟨s, hs, hlt⟩ := hlub (r - cabs z) (by linarith only [hz])
    exact (hreal s hs).mono (by rw [cabs_ofReal_of_nonneg hs.1]; linarith only [hlt])
  · linarith only [hle _ ((hmem z).mp hconv), hz]

/-- The radius of convergence is unique: if $r < r'$ were both radii, the series would
and would not converge absolutely at $z = (r + r')/2$. -/
theorem HasRadius.unique {a : ℕ → C} {r r' : ℝ} (h : HasRadius a r) (h' : HasRadius a r') :
    r = r' := by
  by_contra hne
  have key : ∀ {r r' : ℝ}, HasRadius a r → HasRadius a r' → r < r' → False := by
    intro r r' h h' hlt
    have hz : cabs (((r + r') / 2 : ℝ) : C) = (r + r') / 2 :=
      cabs_ofReal_of_nonneg (by linarith only [h.1, h'.1])
    exact h.2.2 _ (by rw [hz]; linarith only [hlt]) (h'.2.1 _ (by rw [hz]; linarith only [hlt]))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key h h' hlt
  · exact key h' h hlt

/-- A **convergent power series** (p. 53): one with a nonzero radius of convergence. -/
def IsConvergentPS (a : ℕ → C) : Prop := HasInfiniteRadius a ∨ ∃ r > 0, HasRadius a r

/-! ## The lim sup (pp. 53–55)

"The radius of convergence can be determined in terms of the coefficients." For this
Lang recalls the lim sup of a sequence of real numbers. -/

/-- $x$ is a **point of accumulation** of the real sequence $\{t_n\}$ (p. 53): for every
$\varepsilon$ there are infinitely many $n$ with $\lvert t_n - x\rvert < \varepsilon$. (As
in I §4, "infinitely many" is "beyond every $N$ there is one".) -/
def IsAccumPtR (t : ℕ → ℝ) (x : ℝ) : Prop := ∀ ε > 0, ∀ N, ∃ n ≥ N, |t n - x| < ε

/-- The real sequence $\{t_n\}$ is **bounded**. -/
def IsBoundedSeq (t : ℕ → ℝ) : Prop := ∃ B, ∀ n, |t n| ≤ B

/-- $\limsup t_n = A$ (p. 54): $\{t_n\}$ is bounded and $A$ is the least upper bound of its
points of accumulation. -/
def IsLimsup (t : ℕ → ℝ) (A : ℝ) : Prop :=
  IsBoundedSeq t ∧ (∀ x, IsAccumPtR t x → x ≤ A) ∧ ∀ ε > 0, ∃ x, IsAccumPtR t x ∧ A - ε < x

/-- $\limsup t_n = \infty$ (p. 54): $\{t_n\}$ is not bounded from above. -/
def UnboundedAbove (t : ℕ → ℝ) : Prop := ∀ B, ∃ n, B < t n

/-- The limit of a sequence is a point of accumulation of it. -/
theorem isAccumPtR_of_seqTendsto {t : ℕ → ℝ} {x : ℝ} (h : Reals.SeqTendsto t x) :
    IsAccumPtR t x := fun ε hε N => by
  obtain ⟨M, hM⟩ := h ε hε
  exact ⟨max N M, le_max_left N M, hM _ (le_max_right N M)⟩

/-- A point of accumulation of $t_{\psi(0)}, t_{\psi(1)}, \dots$, where $\psi(n) \ge n$,
is one of $\{t_n\}$. -/
theorem IsAccumPtR.of_comp {t : ℕ → ℝ} {ψ : ℕ → ℕ} (hψ : ∀ n, n ≤ ψ n) {x : ℝ}
    (h : IsAccumPtR (t ∘ ψ) x) : IsAccumPtR t x := fun ε hε N => by
  obtain ⟨n, hn, hx⟩ := h ε hε N
  exact ⟨ψ n, hn.trans (hψ n), hx⟩

/-- A bounded sequence has a point of accumulation (Bolzano–Weierstrass). -/
theorem exists_isAccumPtR {t : ℕ → ℝ} (ht : IsBoundedSeq t) : ∃ x, IsAccumPtR t x := by
  obtain ⟨B, hB⟩ := ht
  obtain ⟨x, g, hg, hx⟩ := Reals.bolzano_weierstrass hB
  exact ⟨x, (isAccumPtR_of_seqTendsto hx).of_comp hg.id_le⟩

/-- If $t_n \le B$ for all $n \ge N$, every point of accumulation is $\le B$. -/
theorem IsAccumPtR.le_of_le {t : ℕ → ℝ} {x B : ℝ} (h : IsAccumPtR t x) {N : ℕ}
    (hB : ∀ n ≥ N, t n ≤ B) : x ≤ B := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn, hx⟩ := h (x - B) (by linarith only [hlt]) N
  linarith only [(abs_lt.mp hx).1, hB n hn]

/-- If $t_n \ge B$ for all $n$, every point of accumulation is $\ge B$. -/
theorem IsAccumPtR.ge_of_ge {t : ℕ → ℝ} {x B : ℝ} (h : IsAccumPtR t x)
    (hB : ∀ n, B ≤ t n) : B ≤ x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, -, hx⟩ := h (B - x) (by linarith only [hlt]) 0
  linarith only [(abs_lt.mp hx).2, hB n]

/-- **The lim sup exists** (p. 54) for a bounded sequence: its points of accumulation
form a nonempty set (Bolzano–Weierstrass), bounded above, so they have a least upper
bound. -/
theorem exists_isLimsup {t : ℕ → ℝ} (ht : IsBoundedSeq t) : ∃ A, IsLimsup t A := by
  obtain ⟨x₀, hx₀⟩ := exists_isAccumPtR ht
  obtain ⟨B, hB⟩ := ht
  obtain ⟨A, hle, hlub⟩ := Reals.exists_lub (S := {x | IsAccumPtR t x}) ⟨x₀, hx₀⟩
    ⟨B, fun x hx => IsAccumPtR.le_of_le hx (N := 0) fun n _ => (abs_le.mp (hB n)).2⟩
  exact ⟨A, ⟨B, hB⟩, hle, hlub⟩

/-- **The lim sup is a point of accumulation** (p. 54: "the reader will verify at once").
Given $\varepsilon$, some point of accumulation $x$ lies within $\varepsilon/2$ below $A$,
and infinitely many $t_n$ lie within $\varepsilon/2$ of $x$. -/
theorem IsLimsup.isAccumPtR {t : ℕ → ℝ} {A : ℝ} (h : IsLimsup t A) : IsAccumPtR t A := by
  intro ε hε N
  obtain ⟨x, hx, hAx⟩ := h.2.2 (ε / 2) (half_pos hε)
  have hxA := h.2.1 x hx
  obtain ⟨n, hn, hnx⟩ := hx (ε / 2) (half_pos hε) N
  refine ⟨n, hn, abs_lt.mpr ⟨?_, ?_⟩⟩ <;>
    linarith only [abs_lt.mp hnx, hxA, hAx]

/-- The lim sup is unique: each is a point of accumulation, so is $\le$ the other. -/
theorem IsLimsup.unique {t : ℕ → ℝ} {A A' : ℝ} (h : IsLimsup t A) (h' : IsLimsup t A') :
    A = A' :=
  le_antisymm (h'.2.1 A h.isAccumPtR) (h.2.1 A' h'.isAccumPtR)

/-- **Properties of the lim sup**, first part: given $\varepsilon$, only finitely
many $n$ have $t_n \ge A + \varepsilon$ (p. 54).

If there were infinitely many, choose for each $N$ one such $n = \psi(N) \ge N$. The
sequence $t_{\psi(N)}$ is bounded, so has a point of accumulation $a$
(Bolzano–Weierstrass), which is one of $\{t_n\}$ too, and $a \ge A + \varepsilon$:
contrary to $A$ being an upper bound of the points of accumulation. -/
theorem IsLimsup.eventually_lt {t : ℕ → ℝ} {A : ℝ} (h : IsLimsup t A) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, t n < A + ε := by
  by_contra hne
  push Not at hne
  choose ψ hψN hψ using hne
  have hbdd : IsBoundedSeq (t ∘ ψ) := by
    obtain ⟨B, hB⟩ := h.1
    exact ⟨B, fun n => hB (ψ n)⟩
  obtain ⟨a, ha⟩ := exists_isAccumPtR hbdd
  have haA := h.2.1 a (ha.of_comp hψN)
  have hge := ha.ge_of_ge fun n => hψ n
  linarith only [haA, hge, hε]

/-- **Properties of the lim sup**, second part: given $\varepsilon$, there are infinitely
many $n$ with $t_n > A - \varepsilon$, since $A$ is a point of accumulation. -/
theorem IsLimsup.frequently_gt {t : ℕ → ℝ} {A : ℝ} (h : IsLimsup t A) {ε : ℝ} (hε : 0 < ε) :
    ∀ N, ∃ n ≥ N, A - ε < t n := fun N => by
  obtain ⟨n, hn, h'⟩ := h.isAccumPtR ε hε N
  exact ⟨n, hn, by linarith only [(abs_lt.mp h').1]⟩

/-! "We leave it to the reader to verify that if a number $A$ has the above properties,
then it is the lim sup of the sequence." *Hint:* a point of accumulation $x > A$ would
need infinitely many $t_n$ near $x$, hence $\ge A + \varepsilon$ for
$\varepsilon = (x - A)/2$; and the two properties together make $A$ itself a point of
accumulation.

<details><summary>Solution</summary> -/

/-- **Converse of the properties of the lim sup** (p. 54, for the reader). -/
theorem isLimsup_of {t : ℕ → ℝ} {A : ℝ} (ht : IsBoundedSeq t)
    (h₁ : ∀ ε > 0, ∃ N, ∀ n ≥ N, t n < A + ε) (h₂ : ∀ ε > 0, ∀ N, ∃ n ≥ N, A - ε < t n) :
    IsLimsup t A := by
  refine ⟨ht, fun x hx => ?_, fun ε hε => ⟨A, ?_, by linarith only [hε]⟩⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := h₁ ((x - A) / 2) (by linarith only [hlt])
    have := hx.le_of_le (N := N) fun n hn => (hN n hn).le
    linarith only [this, hlt]
  · intro ε' hε' N
    obtain ⟨N₁, hN₁⟩ := h₁ ε' hε'
    obtain ⟨n, hn, hgt⟩ := h₂ ε' hε' (max N N₁)
    exact ⟨n, le_of_max_le_left hn,
      abs_lt.mpr ⟨by linarith only [hgt], by linarith only [hN₁ n (le_of_max_le_right hn)]⟩⟩

/-! </details>

"As an exercise, you should prove", for sequences of real numbers $t_n, s_n \ge 0$ with
$t = \limsup t_n$ and $s = \limsup s_n$: $\limsup(t_n + s_n) \le t + s$;
$\limsup(t_n s_n) \le ts$; and if $\lim t_n$ exists, then $t = \lim t_n$. (Lang allows
$s = \infty$ in the second; we treat bounded sequences.) Only the third is used below, for
Corollary 2.7. *Hint:* bound $t_n + s_n$ and $t_ns_n$ for large $n$ with the first
property of the lim sup, then use `IsAccumPtR.le_of_le`.

<details><summary>Solution</summary> -/

/-- A convergent sequence of reals is bounded. -/
theorem isBoundedSeq_of_seqTendsto {t : ℕ → ℝ} {L : ℝ} (h : Reals.SeqTendsto t L) :
    IsBoundedSeq t := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  refine ⟨|L| + 1 + ∑ k ∈ range N, |t k|, fun n => ?_⟩
  have hsum : 0 ≤ ∑ k ∈ range N, |t k| := sum_nonneg fun k _ => abs_nonneg _
  rcases lt_or_ge n N with hn | hn
  · have := single_le_sum (fun k _ => abs_nonneg (t k)) (mem_range.mpr hn)
    linarith only [this, abs_nonneg L]
  · have h1 := abs_sub_abs_le_abs_sub (t n) L
    linarith only [h1, hN n hn, hsum]

/-- **Exercise (p. 55), lim sup of a sum:** $\limsup(t_n + s_n) \le t + s$. -/
theorem IsLimsup.add_le {t s : ℕ → ℝ} {T S L : ℝ} (ht : IsLimsup t T) (hs : IsLimsup s S)
    (h : IsLimsup (fun n => t n + s n) L) : L ≤ T + S := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨N₁, hN₁⟩ := ht.eventually_lt (by positivity : 0 < ε / 4)
  obtain ⟨N₂, hN₂⟩ := hs.eventually_lt (by positivity : 0 < ε / 4)
  have := h.isAccumPtR.le_of_le (N := max N₁ N₂) (B := T + S + ε / 2) fun n hn => by
    have h1 := hN₁ n (le_of_max_le_left hn)
    have h2 := hN₂ n (le_of_max_le_right hn)
    linarith only [h1, h2]
  linarith only [this, hε]

/-- **Exercise (p. 55), lim sup of a product:** $\limsup(t_ns_n) \le ts$ for
$t_n, s_n \ge 0$. For large $n$, $t_ns_n \le (t + \varepsilon)(s + \varepsilon)$. -/
theorem IsLimsup.mul_le {t s : ℕ → ℝ} {T S L : ℝ} (ht0 : ∀ n, 0 ≤ t n) (hs0 : ∀ n, 0 ≤ s n)
    (ht : IsLimsup t T) (hs : IsLimsup s S) (h : IsLimsup (fun n => t n * s n) L) :
    L ≤ T * S := by
  have hT : 0 ≤ T := ht.isAccumPtR.ge_of_ge ht0
  have hS : 0 ≤ S := hs.isAccumPtR.ge_of_ge hs0
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set δ := min 1 (ε / (2 * (T + S + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (T + S + 1) ≤ ε / 2 := by
    have := min_le_right 1 (ε / (2 * (T + S + 1)))
    rw [← hδ] at this
    calc δ * (T + S + 1) ≤ ε / (2 * (T + S + 1)) * (T + S + 1) := by gcongr
      _ = ε / 2 := by field_simp
  obtain ⟨N₁, hN₁⟩ := ht.eventually_lt hδ0
  obtain ⟨N₂, hN₂⟩ := hs.eventually_lt hδ0
  have := h.isAccumPtR.le_of_le (N := max N₁ N₂) (B := (T + δ) * (S + δ)) fun n hn =>
    mul_le_mul (hN₁ n (le_of_max_le_left hn)).le (hN₂ n (le_of_max_le_right hn)).le
      (hs0 n) (by linarith only [hT, hδ0])
  nlinarith only [this, hδε, hδ0, hδ1, hT, hS, hε]

/-- **Exercise (p. 55), the limit is the lim sup:** if $\lim t_n = L$, then
$\limsup t_n = L$. -/
theorem isLimsup_of_seqTendsto {t : ℕ → ℝ} {L : ℝ} (h : Reals.SeqTendsto t L) :
    IsLimsup t L := by
  refine isLimsup_of (isBoundedSeq_of_seqTendsto h) (fun ε hε => ?_) fun ε hε N => ?_
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => by linarith only [(abs_lt.mp (hN n hn)).2]⟩
  · obtain ⟨n, hn, h'⟩ := isAccumPtR_of_seqTendsto h ε hε N
    exact ⟨n, hn, by linarith only [(abs_lt.mp h').1]⟩

/-! </details> -/

/-! ## Appendix: $n$-th roots of real numbers

Lang writes $\lvert a_n\rvert^{1/n}$ for the positive $n$-th root. These are facts about
$\mathbb R$; we take $t^{1/n}$ to be Mathlib's real power `t ^ (1/n : ℝ)` and use its
basic properties. The one limit we need, $c^{1/n} \to 1$, we prove from Bernoulli's
inequality $(1 + x)^n \ge 1 + nx$. -/

/-- $t^{1/n}$, the positive $n$-th root of $t \ge 0$. -/
noncomputable def root (n : ℕ) (t : ℝ) : ℝ := t ^ ((n : ℝ)⁻¹)

theorem root_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ root n t := Real.rpow_nonneg ht _

/-- $(t^{1/n})^n = t$. -/
theorem root_pow_self {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : n ≠ 0) : root n t ^ n = t :=
  Real.rpow_inv_natCast_pow ht hn

/-- $(q^n)^{1/n} = q$ for $q \ge 0$. -/
theorem root_pow {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : n ≠ 0) : root n (q ^ n) = q :=
  Real.pow_rpow_inv_natCast hq hn

/-- $t^{1/n} \le q$ if and only if $t \le q^n$. -/
theorem root_le_iff {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) {n : ℕ} (hn : n ≠ 0) :
    root n t ≤ q ↔ t ≤ q ^ n := by
  rw [← pow_le_pow_iff_left₀ (root_nonneg n ht) hq hn, root_pow_self ht hn]

/-- $q \le t^{1/n}$ if and only if $q^n \le t$. -/
theorem le_root_iff {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) {n : ℕ} (hn : n ≠ 0) :
    q ≤ root n t ↔ q ^ n ≤ t := by
  rw [← pow_le_pow_iff_left₀ hq (root_nonneg n ht) hn, root_pow_self ht hn]

/-- $(st)^{1/n} = s^{1/n}t^{1/n}$. -/
theorem root_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    root n (s * t) = root n s * root n t :=
  Real.mul_rpow hs ht

/-- $(1/t)^{1/n} = 1/t^{1/n}$. -/
theorem root_inv {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : root n t⁻¹ = (root n t)⁻¹ :=
  Real.inv_rpow ht _

/-- For $c \ge 1$: $1 \le c^{1/n} \le 1 + (c - 1)/n$, the second by Bernoulli's inequality
$(1 + (c-1)/n)^n \ge 1 + n \cdot (c - 1)/n = c$. -/
theorem root_bounds {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : n ≠ 0) :
    1 ≤ root n c ∧ root n c ≤ 1 + (c - 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hx : 0 ≤ (c - 1) / n := div_nonneg (by linarith only [hc]) hn'.le
  constructor
  · rw [le_root_iff (by linarith only [hc]) zero_le_one hn, one_pow]
    exact hc
  · rw [root_le_iff (by linarith only [hc]) (by linarith only [hx]) hn]
    have := one_add_mul_le_pow (a := (c - 1) / n) (by linarith only [hx]) n
    rw [mul_div_cancel₀ _ hn'.ne'] at this
    linarith only [this]

/-- $c^{1/n} \to 1$ for every $c > 0$. For $c \ge 1$ by the bounds above; for $c < 1$,
$c^{1/n} = 1/y$ with $y = (1/c)^{1/n} \to 1$. -/
theorem seqTendsto_root_const {c : ℝ} (hc : 0 < c) : Reals.SeqTendsto (fun n => root n c) 1 := by
  have key : ∀ {c : ℝ}, 1 ≤ c → ∀ ε > 0, ∃ N, ∀ n ≥ N, 1 ≤ root n c ∧ root n c < 1 + ε := by
    intro c hc ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((c - 1) / ε)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by omega
    have hnN : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    obtain ⟨h1, h2⟩ := root_bounds hc hn0
    refine ⟨h1, h2.trans_lt ?_⟩
    have hlt : (c - 1) / n < ε := by
      rw [div_lt_iff₀ (by linarith only [hnN, (N.cast_nonneg : (0 : ℝ) ≤ N)])]
      rw [div_lt_iff₀ hε] at hN
      nlinarith only [hN, hnN, hε]
    linarith only [hlt]
  intro ε hε
  rcases le_or_gt 1 c with h1 | h1
  · obtain ⟨N, hN⟩ := key h1 ε hε
    exact ⟨N, fun n hn => abs_lt.mpr ⟨by linarith only [(hN n hn).1, hε],
      by linarith only [(hN n hn).2]⟩⟩
  · have hc' : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr h1.le
    obtain ⟨N, hN⟩ := key hc' ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hy1, hy2⟩ := hN n hn
    have heq : root n c = (root n c⁻¹)⁻¹ := by rw [root_inv hc.le, inv_inv]
    change |root n c - 1| < ε
    rw [heq]
    set y := root n c⁻¹
    have hy0 : 0 < y := by linarith only [hy1]
    have hyy : y⁻¹ * y = 1 := inv_mul_cancel₀ hy0.ne'
    have hinv0 : 0 < y⁻¹ := inv_pos.mpr hy0
    have hinv1 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1
    refine abs_lt.mpr ⟨?_, by linarith only [hinv1, hε]⟩
    nlinarith only [hyy, hy2, hinv0, hε]

/-! ## The radius from the coefficients (pp. 55–56) -/

/-- If $\lvert a_n\rvert^{1/n} \le q$ for all large $n$ and $q\lvert z\rvert < 1$, then
$\sum a_nz^n$ converges absolutely: $\lvert a_nz^n\rvert \le (q\lvert z\rvert)^n$, a
geometric series. -/
theorem absConvAt_of_root_le {a : ℕ → C} {q : ℝ} (hq : 0 ≤ q) {N : ℕ}
    (h : ∀ n ≥ N, root n (cabs (a n)) ≤ q) {z : C} (hz : q * cabs z < 1) : AbsConvAt a z := by
  have hz0 := cabs_nonneg z
  refine absConv_of_le (c := fun n => 1 * (q * cabs z) ^ n) (fun n => by positivity)
    (rconverges_geom (by positivity) hz zero_le_one) (N := max N 1) fun n hn => ?_
  have hn0 : n ≠ 0 := by have := le_of_max_le_right hn; omega
  have ha : cabs (a n) ≤ q ^ n :=
    (root_le_iff (cabs_nonneg _) hq hn0).mp (h n (le_of_max_le_left hn))
  rw [cabs_term, one_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right ha (pow_nonneg hz0 n)

/-- If $\lvert a_n\rvert^{1/n} \ge q$ for infinitely many $n$ and $q\lvert z\rvert \ge 1$,
then $\sum a_nz^n$ does not converge absolutely: for those $n$,
$\lvert a_nz^n\rvert \ge (q\lvert z\rvert)^n \ge 1$, so "its $n$-th term does not even tend
to $0$". -/
theorem not_absConvAt_of_le_root {a : ℕ → C} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ N, ∃ n ≥ N, q ≤ root n (cabs (a n))) {z : C} (hz : 1 ≤ q * cabs z) :
    ¬ AbsConvAt a z := by
  intro hconv
  obtain ⟨N, hN⟩ := RConverges.tendsto_zero hconv 1 one_pos
  obtain ⟨n, hn, hqn⟩ := h (max N 1)
  have hn0 : n ≠ 0 := by have := le_of_max_le_right hn; omega
  have ha : q ^ n ≤ cabs (a n) := (le_root_iff (cabs_nonneg _) hq hn0).mp hqn
  have hterm : 1 ≤ cabs (a n * z ^ n) := by
    rw [cabs_term]
    calc (1 : ℝ) = 1 ^ n := (one_pow n).symm
      _ ≤ (q * cabs z) ^ n := pow_le_pow_left₀ zero_le_one hz n
      _ = q ^ n * cabs z ^ n := mul_pow _ _ _
      _ ≤ cabs (a n) * cabs z ^ n :=
          mul_le_mul_of_nonneg_right ha (pow_nonneg (cabs_nonneg z) n)
  have hlt : |cabs (a n * z ^ n) - 0| < 1 := hN n (le_of_max_le_left hn)
  rw [sub_zero, abs_of_nonneg (cabs_nonneg _)] at hlt
  linarith only [hterm, hlt]

/-- **Theorem 2.6** (p. 55). Let $r$ be the radius of convergence of $\sum a_nz^n$. Then
$$\frac1r = \limsup \lvert a_n\rvert^{1/n}.$$
Here, the case $t = \limsup \lvert a_n\rvert^{1/n} \ne 0, \infty$: the radius is $1/t$.

Lang's proof. Given $\varepsilon$, for all but finitely many $n$,
$\lvert a_n\rvert^{1/n} < t + \varepsilon$, so $\lvert a_n\rvert \le (t + \varepsilon)^n$,
and the series converges absolutely for $\lvert z\rvert < 1/(t + \varepsilon)$, by
comparison with the geometric series. Conversely, for infinitely many $n$,
$\lvert a_n\rvert^{1/n} \ge t - \varepsilon$, so $\lvert a_n\rvert \ge (t - \varepsilon)^n$,
and the series does not converge for $\lvert z\rvert = 1/(t - \varepsilon)$. Below, for
a given $z$ we choose $\varepsilon$ so that $\lvert z\rvert < 1/(t + \varepsilon)$, or
$\lvert z\rvert \ge 1/(t - \varepsilon)$. -/
theorem radius_of_limsup {a : ℕ → C} {t : ℝ} (h : IsLimsup (fun n => root n (cabs (a n))) t)
    (ht : 0 < t) : HasRadius a (1 / t) := by
  refine ⟨by positivity, fun z hz => ?_, fun z hz => ?_⟩
  · have hz0 := cabs_nonneg z
    have hz' : t * cabs z < 1 := by
      rw [lt_div_iff₀ ht] at hz
      linarith only [hz]
    set ε := (1 - t * cabs z) / (cabs z + 1) with hε_def
    have hε : 0 < ε := div_pos (by linarith only [hz']) (by linarith only [hz0])
    obtain ⟨N, hN⟩ := h.eventually_lt hε
    refine absConvAt_of_root_le (q := t + ε) (by linarith only [ht, hε]) (N := N)
      (fun n hn => (hN n hn).le) ?_
    have hεz : ε * cabs z < 1 - t * cabs z := by
      rw [hε_def, div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [hz0])]
      nlinarith only [hz', hz0]
    linarith only [hεz]
  · have hz' : 1 < t * cabs z := by
      rw [div_lt_iff₀ ht] at hz
      linarith only [hz]
    have hz0 : 0 < cabs z := by
      by_contra hle
      push Not at hle
      nlinarith only [hz', hle, ht, cabs_nonneg z]
    have hq : t - (t - 1 / cabs z) = 1 / cabs z := by ring
    refine not_absConvAt_of_le_root (q := 1 / cabs z) (by positivity) (fun N => ?_) ?_
    · have hε : 0 < t - 1 / cabs z := by
        rw [sub_pos, div_lt_iff₀ hz0]
        linarith only [hz']
      obtain ⟨n, hn, h'⟩ := h.frequently_gt hε N
      exact ⟨n, hn, by rw [← hq]; exact h'.le⟩
    · rw [one_div, inv_mul_cancel₀ hz0.ne']

/-- An unbounded sequence exceeds any bound beyond any $N$: before $N$ there are only
finitely many terms. -/
theorem UnboundedAbove.frequently {t : ℕ → ℝ} (h : UnboundedAbove t) (B : ℝ) (N : ℕ) :
    ∃ n ≥ N, B < t n := by
  obtain ⟨n, hn⟩ := h (|B| + ∑ k ∈ range N, |t k|)
  refine ⟨n, ?_, by linarith only [hn, le_abs_self B,
    (sum_nonneg fun k _ => abs_nonneg (t k) : 0 ≤ ∑ k ∈ range N, |t k|)]⟩
  by_contra hlt
  push Not at hlt
  have := single_le_sum (fun k _ => abs_nonneg (t k)) (mem_range.mpr hlt)
  linarith only [this, hn, le_abs_self (t n), abs_nonneg B]

/-! "The case when $t = 0$ or $\infty$ will be left to the reader. The above arguments
apply, even with some simplifications." If $t = 0$ the series converges absolutely for
every $z$, and if the sequence $\lvert a_n\rvert^{1/n}$ is unbounded it converges
absolutely only at $z = 0$. *Hint:* for a given $z \ne 0$, take $q$ with
$q\lvert z\rvert < 1$, resp. $q = 1/\lvert z\rvert$, in the two lemmas above.

<details><summary>Solution</summary> -/

/-- **Theorem 2.6, case $t = 0$:** if $\limsup \lvert a_n\rvert^{1/n} = 0$, the radius
of convergence is infinity. -/
theorem infiniteRadius_of_limsup_zero {a : ℕ → C}
    (h : IsLimsup (fun n => root n (cabs (a n))) 0) : HasInfiniteRadius a := by
  intro z
  have hz0 := cabs_nonneg z
  have hε : (0 : ℝ) < 1 / (cabs z + 1) := by positivity
  obtain ⟨N, hN⟩ := h.eventually_lt hε
  refine absConvAt_of_root_le hε.le (N := N) (fun n hn => ?_) ?_
  · have := hN n hn
    rw [zero_add] at this
    exact this.le
  · rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith only [hz0])]
    linarith only

/-- **Theorem 2.6, case $t = \infty$:** if $\lvert a_n\rvert^{1/n}$ is unbounded, the
radius of convergence is $0$. -/
theorem radius_zero_of_unbounded {a : ℕ → C}
    (h : UnboundedAbove (fun n => root n (cabs (a n)))) : HasRadius a 0 := by
  refine ⟨le_rfl, fun z hz => absurd hz (not_lt.mpr (cabs_nonneg z)), fun z hz => ?_⟩
  refine not_absConvAt_of_le_root (q := 1 / cabs z) (by positivity) (fun N => ?_) ?_
  · obtain ⟨n, hn, h'⟩ := h.frequently (1 / cabs z) N
    exact ⟨n, hn, h'.le⟩
  · rw [one_div, inv_mul_cancel₀ hz.ne']

/-! </details> -/

/-- **Corollary 2.7** (p. 56). If $\lim \lvert a_n\rvert^{1/n} = t$ exists, then
$r = 1/t$: the limit is the only point of accumulation, so it is the lim sup (the
exercise above), and Theorem 2.6 applies. -/
theorem radius_of_tendsto {a : ℕ → C} {t : ℝ}
    (h : Reals.SeqTendsto (fun n => root n (cabs (a n))) t) (ht : 0 < t) :
    HasRadius a (1 / t) :=
  radius_of_limsup (isLimsup_of_seqTendsto h) ht

/-- **Corollary 2.7, case $t = 0$:** if $\lim \lvert a_n\rvert^{1/n} = 0$, the radius of
convergence is infinity. -/
theorem infiniteRadius_of_tendsto_zero {a : ℕ → C}
    (h : Reals.SeqTendsto (fun n => root n (cabs (a n))) 0) : HasInfiniteRadius a :=
  infiniteRadius_of_limsup_zero (isLimsup_of_seqTendsto h)

/-- Each term of a convergent series of reals $\ge 0$ is at most its sum. -/
theorem RSumsTo.term_le {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {L : ℝ} (h : RSumsTo c L) (n : ℕ) :
    c n ≤ L := by
  have := h.partialSum_le hc (n + 1)
  rw [partialSum_succ] at this
  linarith only [this, partialSum_nonneg hc n]

/-- **Corollary 2.8** (p. 56). If $\sum a_nz^n$ has radius of convergence $r > 0$, there is
a $C > 0$ such that, if $A > 1/r$, then $\lvert a_n\rvert \le CA^n$ for all $n$.

Let $s = 1/A$, so $0 < s < r$. Then $\sum \lvert a_n\rvert s^n$ converges, so its terms
are bounded by some $C$: $\lvert a_n\rvert \le C/s^n = CA^n$. (Our $C$ depends on $A$, as
it must: Lang's proof also takes $s = 1/A$ first.) -/
theorem coeff_le_of_radius {a : ℕ → C} {r A : ℝ} (h : HasRadius a r) (hr : 0 < r)
    (hA : 1 / r < A) : ∃ K > 0, ∀ n, cabs (a n) ≤ K * A ^ n := by
  have hA0 : 0 < A := lt_trans (by positivity) hA
  have hs : 0 < 1 / A := by positivity
  have hsr : 1 / A < r := by
    rw [div_lt_iff₀ hA0]
    rw [div_lt_iff₀ hr] at hA
    linarith only [hA]
  have hconv := (absConvAt_iff a _).mp
    (h.2.1 ((1 / A : ℝ) : C) (by rw [cabs_ofReal_of_nonneg hs.le]; exact hsr))
  rw [cabs_ofReal_of_nonneg hs.le] at hconv
  obtain ⟨L, hL⟩ := hconv
  have hc0 : ∀ n, 0 ≤ cabs (a n) * (1 / A) ^ n := fun n => by
    have := cabs_nonneg (a n)
    positivity
  have hL0 : 0 ≤ L := (hc0 0).trans (hL.term_le hc0 0)
  refine ⟨L + 1, by linarith only [hL0], fun n => ?_⟩
  have hterm := hL.term_le hc0 n
  have hAn : (1 / A) ^ n * A ^ n = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hA0.ne', one_pow]
  have hAn0 : 0 ≤ A ^ n := pow_nonneg hA0.le n
  calc cabs (a n) = cabs (a n) * (1 / A) ^ n * A ^ n := by rw [mul_assoc, hAn, mul_one]
    _ ≤ L * A ^ n := mul_le_mul_of_nonneg_right hterm hAn0
    _ ≤ (L + 1) * A ^ n := by nlinarith only [hAn0]

/-! ## Stirling's formula and three examples (pp. 56–57)

"In the next examples, we shall use a weak form of Stirling's formula, namely
$n! = n^ne^{-n}u_n$, where $\lim u_n^{1/n} = 1$." Lang sketches its proof from calculus,
comparing $\int_1^n \log x\,dx$ with Riemann sums; we take it from
[the prerequisites](../Prerequisites.html), where it is a fact of the `Calculus` interface
(`stirling`). Lang then writes $a_n \equiv b_n$ when $a_n = b_nu_n$ with
$\lim u_n^{1/n} = 1$, and notes that $a_n$ and $b_n$ then have the same
$\lim a_n^{1/n}$. In the three examples below we use $u_n$ directly. -/

/-- $n^n > 0$ (with $0^0 = 1$). -/
theorem npow_self_pos (n : ℕ) : 0 < (n : ℝ) ^ n := by
  rcases n with _ | n
  · rw [pow_zero]; exact one_pos
  · positivity

section Stirling

open Calculus

-- See `Prerequisites.lean`: results hold for every implementation of `Calculus`.
set_option linter.concreteInstances false

variable [Calculus]

/-- $e^0 = 1$, from $e^0 = e^{0 + 0} = (e^0)^2$ and $e^0 > 0$. -/
theorem exp_zero' : exp 0 = 1 := by
  have h := exp_add 0 0
  rw [add_zero] at h
  have hpos := exp_pos 0
  have h1 : exp 0 * (exp 0 - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h1 with h0 | h0
  · linarith only [h0, hpos]
  · linarith only [h0]

/-- $e^{-n} = (e^{-1})^n$, by $e^{x + y} = e^xe^y$. -/
theorem exp_neg_nat (n : ℕ) : exp (-n) = exp (-1) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, neg_zero, pow_zero, exp_zero']
  | succ n ih =>
    rw [pow_succ, ← ih, ← exp_add]
    congr 1
    push_cast
    ring

/-- $e = 1/e^{-1}$. -/
theorem exp_one_eq : exp 1 = (exp (-1))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← exp_add, add_neg_cancel, exp_zero']

/-- Lang's $u_n = n!/(n^ne^{-n})$. -/
noncomputable def stirlingU (n : ℕ) : ℝ := (n ! : ℝ) / (n ^ n * exp (-n))

/-- **Stirling's formula, weak form** (p. 56): $n! = n^ne^{-n}u_n$, where
$\lim u_n^{1/n} = 1$. -/
theorem stirling' :
    (∀ n, (n ! : ℝ) = n ^ n * exp (-n) * stirlingU n) ∧
      Reals.SeqTendsto (fun n => root n (stirlingU n)) 1 := by
  refine ⟨fun n => ?_, Calculus.stirling⟩
  have hpos : 0 < (n : ℝ) ^ n * exp (-n) := mul_pos (npow_self_pos n) (exp_pos _)
  rw [stirlingU, mul_div_cancel₀ _ hpos.ne']

theorem stirlingU_pos (n : ℕ) : 0 < stirlingU n :=
  div_pos (by positivity) (mul_pos (npow_self_pos n) (exp_pos _))

/-- $(n!)^{1/n} = (n/e)\,u_n^{1/n}$ for $n \ge 1$, since $n! = (n/e)^n u_n$. -/
theorem root_factorial {n : ℕ} (hn : n ≠ 0) :
    root n (n ! : ℝ) = n * exp (-1) * root n (stirlingU n) := by
  have he := exp_pos (-1)
  have heq : (n ! : ℝ) = (n * exp (-1)) ^ n * stirlingU n := by
    rw [stirling'.1 n, exp_neg_nat, mul_pow]
  rw [heq, root_mul (by positivity) (stirlingU_pos n).le, root_pow (by positivity) hn]

/-- For large $n$, $u_n^{1/n} \ge 1/2$. -/
theorem eventually_half_le_root_stirlingU : ∃ N, ∀ n ≥ N, 1 / 2 ≤ root n (stirlingU n) := by
  obtain ⟨N, hN⟩ := stirling'.2 (1 / 2) (by norm_num)
  exact ⟨N, fun n hn => by linarith only [(abs_lt.mp (hN n hn)).1]⟩

/-- **Example: $\sum n!\,z^n$ has radius of convergence $0$** (p. 57):
$n! \equiv n^ne^{-n}$, and $(n!)^{1/n} = (n/e)\,u_n^{1/n} \ge n/(2e)$ is unbounded. -/
theorem radius_factorial : HasRadius (fun n => ((n ! : ℝ) : C)) 0 := by
  apply radius_zero_of_unbounded
  intro B
  obtain ⟨N, hN⟩ := eventually_half_le_root_stirlingU
  have he := exp_pos (-1)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N + 1 : ℝ) (2 * |B| / exp (-1)))
  have hnN : N + 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
  have hn0 : n ≠ 0 := by omega
  refine ⟨n, ?_⟩
  change B < root n (cabs (((n ! : ℝ)) : C))
  rw [cabs_ofReal_of_nonneg (by positivity), root_factorial hn0]
  have h1 := hN n (by omega)
  have h2 : 2 * |B| / exp (-1) < n := (le_max_right _ _).trans_lt hn
  rw [div_lt_iff₀ he] at h2
  have h3 : n * exp (-1) * (1 / 2) ≤ n * exp (-1) * root n (stirlingU n) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith only [h2, h3, le_abs_self B]

/-- **Example: $\sum z^n/n!$ has radius of convergence infinity** (p. 57):
$(1/n!)^{1/n} = e/(n\,u_n^{1/n}) \le 2e/n \to 0$. (We already knew this from
p. 52.) -/
theorem infiniteRadius_expCoeff : HasInfiniteRadius (expCoeff : ℕ → C) := by
  apply infiniteRadius_of_tendsto_zero
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_half_le_root_stirlingU
  have he := exp_pos (-1)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (exp (-1) * ε))
  refine ⟨max (N + 1) M, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by have := le_max_left (N + 1) M; omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have h1 := hN n (by have := le_max_left (N + 1) M; omega)
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  change |root n (cabs (expCoeff n : C)) - 0| < ε
  rw [cabs_expCoeff, root_inv (by positivity), root_factorial hn0, sub_zero]
  have hprod : 0 < n * exp (-1) * root n (stirlingU n) := by
    have := root_nonneg n (stirlingU_pos n).le
    positivity
  rw [abs_of_pos (inv_pos.mpr hprod)]
  rw [div_lt_iff₀ (by positivity)] at hM
  have hMe : 0 < (M : ℝ) * exp (-1) := by
    by_contra hle
    push Not at hle
    nlinarith only [hM, hle, hε]
  have h3 : n * exp (-1) * (1 / 2) ≤ n * exp (-1) * root n (stirlingU n) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (M : ℝ) * exp (-1) ≤ n * exp (-1) := mul_le_mul_of_nonneg_right hMn he.le
  calc (n * exp (-1) * root n (stirlingU n))⁻¹ ≤ (M * exp (-1) / 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith only [h3, h4])
    _ = 2 / (M * exp (-1)) := by rw [inv_div]
    _ < ε := by
        rw [div_lt_iff₀ hMe]
        linarith only [hM, show ε * (M * exp (-1)) = M * (exp (-1) * ε) by ring]

/-- **Example: $\sum (n!/n^n)\,z^n$ has radius of convergence $e$** (p. 57):
$n!/n^n = e^{-n}u_n$, so $(n!/n^n)^{1/n} = e^{-1}u_n^{1/n} \to e^{-1}$ (Corollary 2.7). -/
theorem radius_factorial_div_pow :
    HasRadius (fun n => (((n ! : ℝ) / n ^ n : ℝ) : C)) (exp 1) := by
  have he := exp_pos (-1)
  have hroot : ∀ n, n ≠ 0 →
      root n (cabs ((((n ! : ℝ) / n ^ n : ℝ)) : C)) = exp (-1) * root n (stirlingU n) := by
    intro n hn
    have heq : (n ! : ℝ) / n ^ n = exp (-1) ^ n * stirlingU n := by
      rw [stirling'.1 n, exp_neg_nat, mul_assoc, mul_div_cancel_left₀ _ (npow_self_pos n).ne']
    rw [cabs_ofReal_of_nonneg (by rw [heq]; have := stirlingU_pos n; positivity), heq,
      root_mul (by positivity) (stirlingU_pos n).le, root_pow he.le hn]
  rw [exp_one_eq, inv_eq_one_div]
  refine radius_of_tendsto (fun ε hε => ?_) he
  obtain ⟨N, hN⟩ := stirling'.2 (ε / exp (-1)) (by positivity)
  refine ⟨N + 1, fun n hn => ?_⟩
  change |root n (cabs ((((n ! : ℝ) / n ^ n : ℝ)) : C)) - exp (-1)| < ε
  rw [hroot n (by omega), ← mul_sub_one, abs_mul, abs_of_pos he]
  have := hN n (by omega)
  rw [lt_div_iff₀ he] at this
  linarith only [this]

end Stirling

/-! ## The ratio test and the binomial series (pp. 57–58) -/

/-- $t^{1/n}$ increases with $t$. -/
theorem root_le_root {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) : root n s ≤ root n t :=
  Real.rpow_le_rpow hs hst (by positivity)

/-- If $a_{k+1}/a_k \le q$ for $k \ge n_0$, then $a_n \le a_{n_0}q^{n - n_0}$, written
$C_2 q^n$ with $C_2 = a_{n_0}/q^{n_0}$ (by induction). -/
theorem le_of_ratio_le {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {q : ℝ} (hq : 0 < q) {n₀ : ℕ}
    (h : ∀ n ≥ n₀, a (n + 1) / a n ≤ q) : ∀ n ≥ n₀, a n ≤ a n₀ / q ^ n₀ * q ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]
  | succ n hn ih =>
    calc a (n + 1) = a (n + 1) / a n * a n := (div_mul_cancel₀ _ (ha n).ne').symm
      _ ≤ q * (a n₀ / q ^ n₀ * q ^ n) :=
          mul_le_mul (h n hn) ih (ha n).le hq.le
      _ = a n₀ / q ^ n₀ * q ^ (n + 1) := by ring

/-- If $a_{k+1}/a_k \ge q$ for $k \ge n_0$, then $a_n \ge C_1 q^n$ with
$C_1 = a_{n_0}/q^{n_0}$. -/
theorem ge_of_ratio_ge {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {q : ℝ} (hq : 0 < q) {n₀ : ℕ}
    (h : ∀ n ≥ n₀, q ≤ a (n + 1) / a n) : ∀ n ≥ n₀, a n₀ / q ^ n₀ * q ^ n ≤ a n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]
  | succ n hn ih =>
    calc a n₀ / q ^ n₀ * q ^ (n + 1) = q * (a n₀ / q ^ n₀ * q ^ n) := by ring
      _ ≤ a (n + 1) / a n * a n := mul_le_mul (h n hn) ih
          (mul_nonneg (div_nonneg (ha n₀).le (pow_nonneg hq.le _)) (pow_nonneg hq.le _))
          (div_pos (ha (n + 1)) (ha n)).le
      _ = a (n + 1) := div_mul_cancel₀ _ (ha n).ne'

/-- **Ratio test** (p. 57). Let $\{a_n\}$ be positive numbers with
$\lim a_{n+1}/a_n = A \ge 0$. Then $\lim a_n^{1/n} = A$ also.

Lang's proof: given $\varepsilon$, from some $n_0$ on,
$A - \varepsilon \le a_{n+1}/a_n \le A + \varepsilon$, so by induction
$C_1(A - \varepsilon)^n \le a_n \le C_2(A + \varepsilon)^n$, and taking $n$-th roots,
$$C_1^{1/n}(A - \varepsilon) \le a_n^{1/n} \le C_2^{1/n}(A + \varepsilon).$$
As $C^{1/n} \to 1$, $\lvert a_n^{1/n} - A\rvert \le 2\varepsilon$ for large $n$. When
$A \le 2\varepsilon$ the left-hand side is replaced by $0$. -/
theorem ratio_test {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {A : ℝ} (hA : 0 ≤ A)
    (h : Reals.SeqTendsto (fun n => a (n + 1) / a n) A) :
    Reals.SeqTendsto (fun n => root n (a n)) A := by
  intro ε hε
  set δ := ε / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨n₀, hn₀⟩ := h δ hδ
  have hratio : ∀ n ≥ n₀, A - δ ≤ a (n + 1) / a n ∧ a (n + 1) / a n ≤ A + δ := fun n hn => by
    have := abs_lt.mp (hn₀ n hn)
    exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  -- the upper bound
  have hU : 0 < A + δ := by linarith only [hA, hδ]
  have hC₂ : 0 < a n₀ / (A + δ) ^ n₀ := by have := ha n₀; positivity
  obtain ⟨N₂, hN₂⟩ := seqTendsto_root_const hC₂ (δ / (A + δ)) (by positivity)
  have hup : ∀ n ≥ max n₀ (max N₂ 1), root n (a n) < A + 2 * δ := fun n hn => by
    have hn₀' := le_of_max_le_left hn
    have hN₂' := le_of_max_le_left (le_of_max_le_right hn)
    have hn0 : n ≠ 0 := by have := le_of_max_le_right (le_of_max_le_right hn); omega
    have hbound := le_of_ratio_le ha hU (fun k hk => (hratio k hk).2) n hn₀'
    have hroot := root_le_root (ha n).le hbound n
    rw [root_mul hC₂.le (by positivity), root_pow hU.le hn0] at hroot
    have hc := (abs_lt.mp (hN₂ n hN₂')).2
    have hc' : root n (a n₀ / (A + δ) ^ n₀) * (A + δ) < (1 + δ / (A + δ)) * (A + δ) :=
      mul_lt_mul_of_pos_right (by linarith only [hc]) hU
    rw [add_mul, one_mul, div_mul_cancel₀ _ hU.ne'] at hc'
    linarith only [hroot, hc']
  -- the lower bound
  have hlow : ∃ N, ∀ n ≥ N, A - 3 * δ < root n (a n) := by
    rcases le_or_gt A (2 * δ) with hsmall | hbig
    · refine ⟨0, fun n _ => ?_⟩
      have := root_nonneg n (ha n).le
      linarith only [this, hsmall, hδ]
    · have hL : 0 < A - δ := by linarith only [hbig, hδ]
      have hC₁ : 0 < a n₀ / (A - δ) ^ n₀ := by have := ha n₀; positivity
      obtain ⟨N₁, hN₁⟩ := seqTendsto_root_const hC₁ (δ / (A - δ)) (by positivity)
      refine ⟨max n₀ (max N₁ 1), fun n hn => ?_⟩
      have hn₀' := le_of_max_le_left hn
      have hN₁' := le_of_max_le_left (le_of_max_le_right hn)
      have hn0 : n ≠ 0 := by have := le_of_max_le_right (le_of_max_le_right hn); omega
      have hbound := ge_of_ratio_ge ha hL (fun k hk => (hratio k hk).1) n hn₀'
      have hroot := root_le_root (by positivity) hbound n
      rw [root_mul hC₁.le (by positivity), root_pow hL.le hn0] at hroot
      have hc := (abs_lt.mp (hN₁ n hN₁')).1
      have hc' : (1 - δ / (A - δ)) * (A - δ) < root n (a n₀ / (A - δ) ^ n₀) * (A - δ) :=
        mul_lt_mul_of_pos_right (by linarith only [hc]) hL
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hL.ne'] at hc'
      linarith only [hroot, hc', hδ]
  obtain ⟨N, hN⟩ := hlow
  refine ⟨max N (max n₀ (max N₂ 1)), fun n hn => abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith only [hN n (le_of_max_le_left hn), hδ_def]
  · linarith only [hup n (le_of_max_le_right hn), hδ_def, hδ]

/-- $\lvert z_0 \cdots z_{n-1}\rvert = \lvert z_0\rvert \cdots \lvert z_{n-1}\rvert$, by
$\lvert vw\rvert = \lvert v\rvert\,\lvert w\rvert$. -/
theorem cabs_prod_range (f : ℕ → C) (n : ℕ) :
    cabs (∏ k ∈ range n, f k) = ∏ k ∈ range n, cabs (f k) := by
  induction n with
  | zero =>
    rw [prod_range_zero, prod_range_zero]
    exact cabs_one
  | succ n ih => rw [prod_range_succ, prod_range_succ, cabs_mul, ih]

/-- The **binomial coefficient** (p. 57)
$$\binom{\alpha}{n} = \frac{\alpha(\alpha - 1)\cdots(\alpha - n + 1)}{n!},$$
for any complex number $\alpha$. -/
noncomputable def binom (α : C) (n : ℕ) : C :=
  (∏ k ∈ range n, (α - ((k : ℝ) : C))) * (((n ! : ℝ)⁻¹ : ℝ) : C)

/-- The absolute value of a binomial coefficient:
$$\lvert\tbinom{\alpha}{n}\rvert = \lvert\alpha\rvert\,\lvert\alpha - 1\rvert \cdots
\lvert\alpha - n + 1\rvert / n!.$$ -/
theorem cabs_binom (α : C) (n : ℕ) :
    cabs (binom α n) = (∏ k ∈ range n, cabs (α - ((k : ℝ) : C))) / n ! := by
  rw [binom, cabs_mul, cabs_prod_range, cabs_ofReal_of_nonneg (by positivity), div_eq_mul_inv]

/-- **Example: the binomial series** (p. 58). If $\alpha$ is not an integer $\ge 0$, the
radius of convergence of
$$(1 + T)^\alpha = B_\alpha(T) = \sum_{n=0}^\infty \binom{\alpha}{n} T^n$$
is $1$.

None of the coefficients $a_n$ is $0$, and
$\lvert a_{n+1}/a_n\rvert = \lvert\alpha - n\rvert/(n + 1)$, which tends to $1$, as
$n - \lvert\alpha\rvert \le \lvert\alpha - n\rvert \le n + \lvert\alpha\rvert$. So the ratio
test gives $\lim \lvert a_n\rvert^{1/n} = 1$, and Corollary 2.7 the radius $1$. -/
theorem radius_binom {α : C} (hα : ∀ k : ℕ, α ≠ ((k : ℝ) : C)) : HasRadius (binom α) 1 := by
  have hfac : ∀ k : ℕ, 0 < cabs (α - ((k : ℝ) : C)) := fun k => by
    rcases (cabs_nonneg (α - ((k : ℝ) : C))).lt_or_eq with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp (eq_zero_of_cabs_eq_zero h.symm)) (hα k)
  have hpos : ∀ n, 0 < cabs (binom α n) := fun n => by
    rw [cabs_binom]
    exact div_pos (prod_pos fun k _ => hfac k) (by positivity)
  have hratio : ∀ n, cabs (binom α (n + 1)) / cabs (binom α n) =
      cabs (α - ((n : ℝ) : C)) / (n + 1) := fun n => by
    have hP : 0 < ∏ k ∈ range n, cabs (α - ((k : ℝ) : C)) := prod_pos fun k _ => hfac k
    have hf : (0 : ℝ) < n ! := by positivity
    rw [cabs_binom, cabs_binom, prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add_one]
    field_simp
  have hlim : Reals.SeqTendsto (fun n => cabs (binom α (n + 1)) / cabs (binom α n)) 1 := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((cabs α + 1) / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hcn : cabs (((n : ℝ) : C)) = n := cabs_ofReal_of_nonneg n.cast_nonneg
    have hup : cabs (α - ((n : ℝ) : C)) ≤ cabs α + n := by
      have := triangle α (-((n : ℝ) : C))
      rwa [← sub_eq_add_neg, cabs_neg, hcn] at this
    have hlo : n ≤ cabs (α - ((n : ℝ) : C)) + cabs α := by
      have := cabs_le_cabs_sub_add ((n : ℝ) : C) α
      rwa [hcn, cabs_sub_comm] at this
    change |cabs (binom α (n + 1)) / cabs (binom α n) - 1| < ε
    rw [hratio, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hn1, div_lt_iff₀ hn1]
    rw [div_lt_iff₀ hε] at hN
    have hα0 := cabs_nonneg α
    constructor <;> nlinarith only [hup, hlo, hN, hnN, hε, hα0]
  have h1 := radius_of_tendsto (ratio_test hpos zero_le_one hlim) one_pos
  rwa [div_one] at h1

/-! **Warning** (p. 58). Nothing has been said about convergence when $\lvert z\rvert$
equals the radius of convergence $r$. Many cases can occur on this circle: our
`HasRadius a r` says nothing about $\lvert z\rvert = r$.

Lang's exercises for this section (the geometric series, $\log(1 + z)$, radii of
convergence of further series, Abel's theorem) are not formalized yet.

## Mathlib's view

Mathlib states convergence of series with `Summable` and `HasSum`, and uniform convergence
with filters (`TendstoUniformlyOn`); here are the comparison test (Theorem 2.2's absolute
half), Theorem 2.3, and the exponential series. -/

example (f : ℕ → ℂ) (c : ℕ → ℝ) (hc : Summable c) (h : ∀ n, ‖f n‖ ≤ c n) : Summable f :=
  Summable.of_norm_bounded hc h

example {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {S : Set ℂ} (h : TendstoUniformlyOn F f Filter.atTop S)
    (hF : ∀ n, ContinuousOn (F n) S) : ContinuousOn f S :=
  h.continuousOn (Filter.Frequently.of_forall hF)

example (z : ℂ) : HasSum (fun n => z ^ n / n !) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

/-! Mathlib's radius of convergence (`FormalMultilinearSeries.radius`) is a value in
$[0, \infty]$, defined for series of multilinear maps. For the binomial series it agrees
with ours: -/

example {α : ℂ} (hα : ∀ k : ℕ, α ≠ k) : (binomialSeries ℂ α).radius = 1 :=
  binomialSeries_radius_eq_one hα

end Nancago.Lang.ComplexAnalysis.Ch02

end
