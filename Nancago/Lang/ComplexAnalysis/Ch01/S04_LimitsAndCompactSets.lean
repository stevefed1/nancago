module

public import Nancago.Lang.ComplexAnalysis.Ch01.S03_ComplexValuedFunctions

/-!
# Chapter I, §4. Limits and Compact Sets

*Lang, Complex Analysis, pp. 17–26.*

This is where complex analysis meets real analysis. Lang defines discs, open and closed
sets, limits and compactness, all in terms of the distance $\lvert z - w\rvert$, and
proves the basic theorems about compact sets (4.1–4.9).

**What this section needs from real analysis.** Apart from the algebra of inequalities,
exactly three facts about $\mathbb R$, all forms of its *completeness*, stated in
[the prerequisites](../Prerequisites.html):

* `Reals.cauchy_tendsto`: real Cauchy sequences converge;
* `Reals.bolzano_weierstrass`: bounded real sequences have convergent subsequences;
* `Reals.exists_lub`: bounded nonempty sets of reals have least upper bounds.

Everything else comes from Lang's axioms for $\mathbb C$ (§1), above all the triangle
inequality (Theorem 1.2). No calculus is used: this section does not mention $\cos$,
$\sin$ or $e^x$. Follow the **Uses** links to see exactly where completeness enters.

**Conventions.** Lang indexes sequences from $1$; Lean's natural numbers start at $0$, so
our sequences are $z_0, z_1, \dots$ and we use $1/(n+1)$ where Lang writes $1/n$. Lang
treats a function "on $S$"; we take a function `f : C → C` together with a set `S` and
only look at its values on `S`.

| Lang | here |
|---|---|
| $D(\alpha, r)$, $\bar D(\alpha, r)$ | `disc α r`, `closedDisc α r` |
| $U$ is open | `IsOpenSet U` |
| boundary point, adherent point, interior point | `IsBoundaryPt`, `IsAdherent`, `IsInteriorPt` |
| $S$ closed, $\bar S$, $S$ bounded | `IsClosedSet S`, `closureOf S`, `IsBoundedSet S` |
| $\lim_{z \to \alpha,\, z \in S} f(z) = w$ | `HasLimit f S α w` |
| $f$ continuous at $\alpha$, on $S$ | `ContinuousAt' f S α`, `ContinuousOn' f S` |
| $\lim_{n\to\infty} z_n = w$, Cauchy | `SeqLim z w`, `IsCauchySeq z` |
| point of accumulation of $\{z_n\}$ | `IsAccumPt z v` |
| $S$ compact | `IsCompactSet S` |
-/

@[expose] public section

open scoped algebraMap

namespace Nancago.Lang.ComplexAnalysis.Ch01

namespace LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-! ## Appendix: distances

Facts about $\lvert z - w\rvert$, and about real and imaginary parts, that Lang uses in
this section without comment; each follows from §1. Lean needs them before their first
use, so they come first in the source file; on this page they are moved to the end. The
last three are the two inequalities Lang does state, on p. 20. -/

/-- $\lvert z - w\rvert = \lvert w - z\rvert$. -/
theorem cabs_sub_comm (z w : C) : cabs (z - w) = cabs (w - z) := by
  rw [← cabs_neg, neg_sub]

/-- The triangle inequality for distances,
$$\lvert a - c\rvert \le \lvert a - b\rvert + \lvert b - c\rvert.$$
This is Theorem 1.2 applied to $(a - b) + (b - c)$. -/
theorem dist_triangle (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c) := by
  have h := triangle (a - b) (b - c)
  rwa [sub_add_sub_cancel] at h

/-- $\lvert z\rvert \le \lvert z - w\rvert + \lvert w\rvert$. -/
theorem cabs_le_cabs_sub_add (z w : C) : cabs z ≤ cabs (z - w) + cabs w := by
  have h := triangle (z - w) w
  rwa [sub_add_cancel] at h

theorem re_ofReal (t : ℝ) : re (t : C) = t := by
  have h : (t : C) = (t : C) + ((0 : ℝ) : C) * i := by push_cast; ring
  rw [h, re_repr]

theorem im_ofReal (t : ℝ) : im (t : C) = 0 := by
  have h : (t : C) = (t : C) + ((0 : ℝ) : C) * i := by push_cast; ring
  rw [h, im_repr]

/-- A real number's absolute value as a complex number is its usual absolute value. -/
theorem cabs_ofReal (t : ℝ) : cabs (t : C) = |t| := by
  rw [cabs, re_ofReal, im_ofReal, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

theorem cabs_zero : cabs (0 : C) = 0 := by
  have h := cabs_ofReal (C := C) 0
  rwa [algebraMap.coe_zero, abs_zero] at h

/-- $\lvert z\rvert = 0$ only for $z = 0$. -/
theorem eq_zero_of_cabs_eq_zero {z : C} (h : cabs z = 0) : z = 0 := by
  have hsq : re z ^ 2 + im z ^ 2 = 0 := by rw [← cabs_sq, h]; ring
  have hre : re z = 0 := by nlinarith [sq_nonneg (re z), sq_nonneg (im z)]
  have him : im z = 0 := by nlinarith [sq_nonneg (re z), sq_nonneg (im z)]
  rw [re_add_im z, hre, him]
  push_cast
  ring

theorem re_sub (z w : C) : re (z - w) = re z - re w := by
  obtain ⟨a, b, rfl⟩ := exists_repr z
  obtain ⟨c, d, rfl⟩ := exists_repr w
  have h : (a : C) + b * i - (c + d * i) = ((a - c : ℝ) : C) + ((b - d : ℝ) : C) * i := by
    push_cast; ring
  rw [h, re_repr, re_repr, re_repr]

theorem im_sub (z w : C) : im (z - w) = im z - im w := by
  obtain ⟨a, b, rfl⟩ := exists_repr z
  obtain ⟨c, d, rfl⟩ := exists_repr w
  have h : (a : C) + b * i - (c + d * i) = ((a - c : ℝ) : C) + ((b - d : ℝ) : C) * i := by
    push_cast; ring
  rw [h, im_repr, im_repr, im_repr]

/-- $\lvert x\rvert \le \lvert z\rvert$ and $\lvert y\rvert \le \lvert z\rvert$, where
$z = x + iy$: Lang's first inequality on p. 20. -/
theorem abs_re_le_cabs (z : C) : |re z| ≤ cabs z :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem abs_im_le_cabs (z : C) : |im z| ≤ cabs z :=
  Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- $\lvert z\rvert \le \lvert x\rvert + \lvert y\rvert$: Lang's second inequality on
p. 20. -/
theorem cabs_le_abs_re_add_abs_im (z : C) : cabs z ≤ |re z| + |im z| := by
  rw [cabs, ← Real.sqrt_sq (by positivity : 0 ≤ |re z| + |im z|)]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_abs (re z), sq_abs (im z), abs_nonneg (re z), abs_nonneg (im z)]

/-! ## Discs and open sets (p. 17) -/

/-- The open disc $D(\alpha, r)$: the $z$ with $\lvert z - \alpha\rvert < r$. -/
def disc (α : C) (r : ℝ) : Set C := {z | cabs (z - α) < r}

/-- The closed disc $\bar D(\alpha, r)$: the $z$ with $\lvert z - \alpha\rvert \le r$. -/
def closedDisc (α : C) (r : ℝ) : Set C := {z | cabs (z - α) ≤ r}

theorem mem_disc {α z : C} {r : ℝ} : z ∈ disc α r ↔ cabs (z - α) < r := Iff.rfl

/-- The centre lies in its own disc. -/
theorem center_mem_disc (α : C) {r : ℝ} (hr : 0 < r) : α ∈ disc α r := by
  rw [mem_disc, sub_self, cabs_zero]
  exact hr

/-- The closed unit disc of §3 is $\bar D(0, 1)$. -/
theorem closedUnitDisc_eq : (closedUnitDisc : Set C) = closedDisc 0 1 := by
  ext z
  change cabs z ≤ 1 ↔ cabs (z - 0) ≤ 1
  rw [sub_zero]

/-- $U$ is **open** if every point of $U$ is the centre of some disc contained in $U$. -/
def IsOpenSet (U : Set C) : Prop := ∀ α ∈ U, ∃ r > 0, disc α r ⊆ U

/-- **Example.** The upper half plane $y > 0$ is open: around a point $\alpha$ with
$\mathrm{Im}\,\alpha > 0$, the disc of radius $\mathrm{Im}\,\alpha$ stays in the half
plane, because
$$\lvert\mathrm{Im}\,z - \mathrm{Im}\,\alpha\rvert \le \lvert z - \alpha\rvert. $$ -/
theorem isOpenSet_upperHalfPlane : IsOpenSet {z : C | 0 < im z} := by
  intro α hα
  refine ⟨im α, hα, fun z hz => ?_⟩
  have h := abs_im_le_cabs (z - α)
  rw [im_sub] at h
  change 0 < im z
  have := mem_disc.mp hz
  linarith only [abs_le.mp (h.trans this.le), this, h, neg_abs_le (im z - im α)]

/-- **Example.** The open first quadrant $x > 0$, $y > 0$ is open: use the disc of radius
$\min(\mathrm{Re}\,\alpha, \mathrm{Im}\,\alpha)$. -/
theorem isOpenSet_firstQuadrant : IsOpenSet {z : C | 0 < re z ∧ 0 < im z} := by
  rintro α ⟨hx, hy⟩
  refine ⟨min (re α) (im α), lt_min hx hy, fun z hz => ?_⟩
  have hd := mem_disc.mp hz
  have h1 := abs_re_le_cabs (z - α)
  have h2 := abs_im_le_cabs (z - α)
  rw [re_sub] at h1
  rw [im_sub] at h2
  have m1 := min_le_left (re α) (im α)
  have m2 := min_le_right (re α) (im α)
  constructor
  · linarith only [neg_abs_le (re z - re α), h1, hd, m1]
  · linarith only [neg_abs_le (im z - im α), h2, hd, m2]

/-- **Example.** The closed first quadrant $x \ge 0$, $y \ge 0$ is *not* open: every
disc around $0$ contains the negative real number $-r/2$. -/
theorem not_isOpenSet_closedQuadrant : ¬ IsOpenSet {z : C | 0 ≤ re z ∧ 0 ≤ im z} := by
  intro h
  have h0 : (0 : C) ∈ {z : C | 0 ≤ re z ∧ 0 ≤ im z} := by
    change 0 ≤ re (0 : C) ∧ 0 ≤ im (0 : C)
    rw [← algebraMap.coe_zero (R := ℝ) (A := C), re_ofReal, im_ofReal]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨r, hr, hsub⟩ := h 0 h0
  have hin : ((-(r / 2) : ℝ) : C) ∈ disc (0 : C) r := by
    rw [mem_disc, sub_zero, cabs_ofReal, abs_neg, abs_of_pos (by positivity)]
    linarith only [hr]
  have := (hsub hin).1
  rw [re_ofReal] at this
  linarith only [this, hr]

/-! ## Boundary, adherent and interior points (pp. 18–19) -/

/-- $\alpha$ is a **boundary point** of $S$ if every disc around $\alpha$ contains points
of $S$ and points not in $S$. -/
def IsBoundaryPt (S : Set C) (α : C) : Prop :=
  ∀ r > 0, (∃ z ∈ S, z ∈ disc α r) ∧ (∃ z ∉ S, z ∈ disc α r)

/-- $\alpha$ is **adherent** to $S$ if every disc around $\alpha$ contains a point of
$S$. -/
def IsAdherent (S : Set C) (α : C) : Prop := ∀ r > 0, ∃ z ∈ S, z ∈ disc α r

/-- $\alpha$ is an **interior point** of $S$ if some disc around $\alpha$ lies in $S$. -/
def IsInteriorPt (S : Set C) (α : C) : Prop := ∃ r > 0, disc α r ⊆ S

/-- "Thus an adherent point can be a boundary point or an interior point of $S$." If no
disc around $\alpha$ lies inside $S$, every disc contains a point outside $S$. -/
theorem isAdherent_iff (S : Set C) (α : C) :
    IsAdherent S α ↔ IsBoundaryPt S α ∨ IsInteriorPt S α := by
  constructor
  · intro h
    by_cases hint : IsInteriorPt S α
    · exact Or.inr hint
    · left
      intro r hr
      refine ⟨h r hr, ?_⟩
      by_contra hout
      exact hint ⟨r, hr, fun z hz => by
        by_contra hzS
        exact hout ⟨z, hzS, hz⟩⟩
  · rintro (h | ⟨r, hr, hsub⟩)
    · exact fun r hr => (h r hr).1
    · intro s hs
      exact ⟨α, hsub (center_mem_disc α hr), center_mem_disc α hs⟩

/-- $S$ is **closed** if it contains all its boundary points. -/
def IsClosedSet (S : Set C) : Prop := ∀ α, IsBoundaryPt S α → α ∈ S

/-- A closed set contains every point adherent to it: such a point is a boundary point
or an interior point, and either way it lies in $S$. -/
theorem mem_of_isAdherent {S : Set C} (hS : IsClosedSet S) {α : C} (h : IsAdherent S α) :
    α ∈ S := by
  rcases (isAdherent_iff S α).mp h with hb | ⟨r, hr, hsub⟩
  · exact hS α hb
  · exact hsub (center_mem_disc α hr)

/-- "The complement of a closed set is then open." A point $\alpha$ outside $S$ is not a
boundary point, so some disc around it misses $S$. -/
theorem isOpenSet_compl {S : Set C} (hS : IsClosedSet S) : IsOpenSet Sᶜ := by
  intro α hα
  by_contra h
  apply hα
  apply mem_of_isAdherent hS
  intro r hr
  by_contra hno
  exact h ⟨r, hr, fun z hz hzS => hno ⟨z, hzS, hz⟩⟩

/-- The **closure** $\bar S$: $S$ together with its boundary points. -/
def closureOf (S : Set C) : Set C := S ∪ {α | IsBoundaryPt S α}

/-- The closure consists exactly of the points adherent to $S$. -/
theorem mem_closureOf_iff (S : Set C) (α : C) : α ∈ closureOf S ↔ IsAdherent S α := by
  constructor
  · rintro (hS | hb)
    · exact fun r hr => ⟨α, hS, center_mem_disc α hr⟩
    · exact fun r hr => (hb r hr).1
  · intro h
    rcases (isAdherent_iff S α).mp h with hb | ⟨r, hr, hsub⟩
    · exact Or.inr hb
    · exact Or.inl (hsub (center_mem_disc α hr))

/-- $S$ is **bounded** if $\lvert z\rvert \le B$ for all $z \in S$, for some $B > 0$. -/
def IsBoundedSet (S : Set C) : Prop := ∃ B > 0, ∀ z ∈ S, cabs z ≤ B

/-! ## Limits and continuity (pp. 19–20) -/

/-- $\lim_{z \to \alpha,\, z \in S} f(z) = w$: given $\varepsilon > 0$ there is
$\delta > 0$ such that $\lvert f(z) - w\rvert < \varepsilon$ whenever $z \in S$ and
$\lvert z - \alpha\rvert < \delta$. (Lang assumes $\alpha$ adherent to $S$; otherwise the
condition holds for every $w$.) -/
def HasLimit (f : C → C) (S : Set C) (α w : C) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S, cabs (z - α) < δ → cabs (f z - w) < ε

/-- $f$ is **continuous at** $\alpha \in S$ if $\lim_{z \to \alpha} f(z) = f(\alpha)$. -/
def ContinuousAt' (f : C → C) (S : Set C) (α : C) : Prop := HasLimit f S α (f α)

/-- $f$ is **continuous on** $S$ if it is continuous at every point of $S$. -/
def ContinuousOn' (f : C → C) (S : Set C) : Prop := ∀ α ∈ S, ContinuousAt' f S α

/-- $\lim_{n \to \infty} z_n = w$: given $\varepsilon > 0$ there is $N$ with
$\lvert z_n - w\rvert < \varepsilon$ for all $n \ge N$. -/
def SeqLim (z : ℕ → C) (w : C) : Prop := ∀ ε > 0, ∃ N, ∀ n ≥ N, cabs (z n - w) < ε

/-- A sequence has at most one limit: if $z_n \to w$ and $z_n \to w'$, then
$\lvert w - w'\rvert \le \lvert w - z_n\rvert + \lvert z_n - w'\rvert$ is as small as we
like. -/
theorem SeqLim.unique {z : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z w') :
    w = w' := by
  by_contra hne
  have hpos : 0 < cabs (w - w') := by
    rcases (cabs_nonneg (w - w')).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (sub_eq_zero.mp (eq_zero_of_cabs_eq_zero heq.symm)) hne
  obtain ⟨N, hN⟩ := h _ (half_pos hpos)
  obtain ⟨N', hN'⟩ := h' _ (half_pos hpos)
  have h1 := hN (max N N') (le_max_left _ _)
  have h2 := hN' (max N N') (le_max_right _ _)
  have := dist_triangle w (z (max N N')) w'
  rw [cabs_sub_comm w (z _)] at this
  linarith only [this, h1, h2]

/-- **Continuity and sequences.** If $f$ is continuous at $v$ and $z_n \to v$ with all
$z_n \in S$, then $f(z_n) \to f(v)$. This is the step "since $f$ is continuous" in the
proofs of Theorems 4.3 and 4.5. -/
theorem SeqLim.comp_continuousAt {f : C → C} {S : Set C} {v : C} {z : ℕ → C}
    (hf : ContinuousAt' f S v) (hz : SeqLim z v) (hS : ∀ n, z n ∈ S) :
    SeqLim (fun n => f (z n)) (f v) := by
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hz δ hδ
  exact ⟨N, fun n hn => hfδ (z n) (hS n) (hN n hn)⟩

/-- A subsequence $z_{\varphi(0)}, z_{\varphi(1)}, \dots$ (with
$\varphi(0) < \varphi(1) < \cdots$) has the same limit, since $\varphi(k) \ge k$. -/
theorem SeqLim.comp_strictMono {z : ℕ → C} {w : C} (h : SeqLim z w) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : SeqLim (z ∘ φ) w := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun k hk => hN (φ k) (hk.trans (hφ.id_le k))⟩

/-- The same for real sequences. -/
theorem Reals.SeqTendsto.comp_strictMono {x : ℕ → ℝ} {a : ℝ} (h : Reals.SeqTendsto x a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Reals.SeqTendsto (x ∘ φ) a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun k hk => hN (φ k) (hk.trans (hφ.id_le k))⟩

/-- **Limits of sums.** If $z_n \to w$ and $z'_n \to w'$ then $z_n + z'_n \to w + w'$.
("As usual, we have the rules for limits of sums, products, quotients as in
calculus.") -/
theorem SeqLim.add {z z' : ℕ → C} {w w' : C} (h : SeqLim z w) (h' : SeqLim z' w') :
    SeqLim (fun n => z n + z' n) (w + w') := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨N', hN'⟩ := h' (ε / 2) (half_pos hε)
  refine ⟨max N N', fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have h2 := hN' n (le_of_max_le_right hn)
  have := triangle (z n - w) (z' n - w')
  rw [show z n - w + (z' n - w') = z n + z' n - (w + w') by ring] at this
  linarith only [this, h1, h2]

/-! ## Cauchy sequences (p. 20)

"$\{z_n\}$ is Cauchy if and only if the sequences $\{x_n\}$ and $\{y_n\}$ of real and
imaginary parts are also Cauchy. Since we know that real Cauchy sequences converge, we
conclude that complex Cauchy sequences also converge." This is the first place where
completeness of $\mathbb R$ is used. -/

/-- $\{z_n\}$ is a **Cauchy sequence**: given $\varepsilon > 0$ there is $N$ with
$\lvert z_m - z_n\rvert < \varepsilon$ for all $m, n \ge N$. -/
def IsCauchySeq (z : ℕ → C) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, cabs (z m - z n) < ε

/-- A complex sequence is Cauchy exactly when its real and imaginary parts are, because
$$\lvert x_m - x_n\rvert, \lvert y_m - y_n\rvert \le \lvert z_m - z_n\rvert
\le \lvert x_m - x_n\rvert + \lvert y_m - y_n\rvert.$$ -/
theorem isCauchySeq_iff (z : ℕ → C) :
    IsCauchySeq z ↔ Reals.IsCauchy (fun n => re (z n)) ∧ Reals.IsCauchy (fun n => im (z n)) := by
  constructor
  · intro h
    constructor
    · intro ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have := abs_re_le_cabs (z m - z n)
      rw [re_sub] at this
      exact this.trans_lt (hN m hm n hn)
    · intro ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have := abs_im_le_cabs (z m - z n)
      rw [im_sub] at this
      exact this.trans_lt (hN m hm n hn)
  · rintro ⟨hx, hy⟩ ε hε
    obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨N', hN'⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨max N N', fun m hm n hn => ?_⟩
    have := cabs_le_abs_re_add_abs_im (z m - z n)
    rw [re_sub, im_sub] at this
    have h1 := hN m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have h2 := hN' m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    linarith only [this, h1, h2]

/-- If the real and imaginary parts converge, to $a$ and $b$, then $z_n \to a + bi$. -/
theorem seqLim_of_re_im {z : ℕ → C} {a b : ℝ} (ha : Reals.SeqTendsto (fun n => re (z n)) a)
    (hb : Reals.SeqTendsto (fun n => im (z n)) b) : SeqLim z ((a : C) + (b : C) * i) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨N', hN'⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨max N N', fun n hn => ?_⟩
  have := cabs_le_abs_re_add_abs_im (z n - ((a : C) + (b : C) * i))
  rw [re_sub, im_sub, re_repr, im_repr] at this
  linarith only [this, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn)]

/-- **Complex Cauchy sequences converge**, because real ones do. -/
theorem IsCauchySeq.exists_seqLim {z : ℕ → C} (h : IsCauchySeq z) : ∃ w, SeqLim z w := by
  obtain ⟨hx, hy⟩ := (isCauchySeq_iff z).mp h
  obtain ⟨a, ha⟩ := Reals.cauchy_tendsto hx
  obtain ⟨b, hb⟩ := Reals.cauchy_tendsto hy
  exact ⟨_, seqLim_of_re_im ha hb⟩

/-! ## Compact sets (pp. 21–22)

"We shall now go through the basic results concerning compact sets." -/

/-- $v$ is a **point of accumulation** of $\{z_n\}$ if for every $\varepsilon > 0$ there
are infinitely many $n$ with $\lvert z_n - v\rvert < \varepsilon$. "Infinitely many" is
expressed as "beyond every $N$ there is such an $n$". -/
def IsAccumPt (z : ℕ → C) (v : C) : Prop := ∀ ε > 0, ∀ N, ∃ n ≥ N, cabs (z n - v) < ε

/-- $v$ is a **point of accumulation of a set** $S$ if every disc around $v$ contains
infinitely many elements of $S$. -/
def IsAccumPtSet (S : Set C) (v : C) : Prop := ∀ ε > 0, {z ∈ S | z ∈ disc v ε}.Infinite

/-- "In particular, a point of accumulation of $S$ is adherent to $S$." -/
theorem IsAccumPtSet.isAdherent {S : Set C} {v : C} (h : IsAccumPtSet S v) :
    IsAdherent S v := by
  intro r hr
  obtain ⟨z, hzS, hz⟩ := (h r hr).nonempty
  exact ⟨z, hzS, hz⟩

/-- $S$ is **compact** if every sequence of elements of $S$ has a point of accumulation
in $S$. -/
def IsCompactSet (S : Set C) : Prop := ∀ z : ℕ → C, (∀ n, z n ∈ S) → ∃ v ∈ S, IsAccumPt z v

/-! Lang lists an equivalent definition, (b): "every sequence of elements of $S$ has a
convergent subsequence whose limit is in $S$", and leaves the equivalence to the reader.
Here are the two directions we need: a point of accumulation is the limit of a
subsequence, and conversely. -/

/-- A point of accumulation is the limit of a subsequence. Choose $\varphi(0)$ with
$\lvert z_{\varphi(0)} - v\rvert < 1$, then $\varphi(1) > \varphi(0)$ with
$\lvert z_{\varphi(1)} - v\rvert < 1/2$, and so on. -/
theorem IsAccumPt.exists_subseq {z : ℕ → C} {v : C} (h : IsAccumPt z v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqLim (z ∘ φ) v := by
  have h' : ∀ k N : ℕ, ∃ n ≥ N, cabs (z n - v) < 1 / ((k : ℝ) + 1) :=
    fun k N => h _ (by positivity) N
  choose g hg_ge hg_lt using h'
  let φ : ℕ → ℕ := fun k => Nat.rec (g 0 0) (fun k prev => g (k + 1) (prev + 1)) k
  have hφ_succ : ∀ k, φ (k + 1) = g (k + 1) (φ k + 1) := fun k => rfl
  have hφ_close : ∀ k, cabs (z (φ k) - v) < 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => exact hg_lt 0 0
    | succ k =>
      rw [hφ_succ]
      exact hg_lt (k + 1) (φ k + 1)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k => ?_, fun ε hε => ?_⟩
  · rw [hφ_succ]
    exact hg_ge (k + 1) (φ k + 1)
  · obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk => ((hφ_close k).trans_le ?_).trans hK⟩
    gcongr

/-- Conversely, the limit of a subsequence is a point of accumulation. -/
theorem isAccumPt_of_subseq {z : ℕ → C} {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : C}
    (h : SeqLim (z ∘ φ) v) : IsAccumPt z v := by
  intro ε hε N
  obtain ⟨K, hK⟩ := h ε hε
  exact ⟨φ (max K N), (le_max_right K N).trans (hφ.id_le _), hK _ (le_max_left K N)⟩

/-- A convergent sequence has only one point of accumulation, its limit: a subsequence
converging to $v$ also converges to the limit $w$, and limits are unique. -/
theorem IsAccumPt.eq_of_seqLim {z : ℕ → C} {v w : C} (hv : IsAccumPt z v)
    (hw : SeqLim z w) : v = w := by
  obtain ⟨φ, hφ, hlim⟩ := hv.exists_subseq
  exact hlim.unique (hw.comp_strictMono hφ)

/-- A point adherent to $S$ is the limit of a sequence in $S$: choose $z_n \in S$ with
$\lvert z_n - \alpha\rvert < 1/(n+1)$. -/
theorem IsAdherent.exists_seq {S : Set C} {α : C} (h : IsAdherent S α) :
    ∃ z : ℕ → C, (∀ n, z n ∈ S) ∧ SeqLim z α := by
  have h' : ∀ n : ℕ, ∃ z ∈ S, z ∈ disc α (1 / ((n : ℝ) + 1)) := fun n => h _ (by positivity)
  choose z hzS hz using h'
  refine ⟨z, hzS, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun n hn => ((mem_disc.mp (hz n)).trans_le ?_).trans hK⟩
  gcongr

/-! ## Theorem 4.1: compact means closed and bounded (p. 22) -/

/-- **Theorem 4.1.** A set of complex numbers is compact if and only if it is closed and
bounded.

*Proof (Lang).* Compact ⇒ bounded: otherwise pick $z_n \in S$ with
$\lvert z_n\rvert > n$; this sequence has no point of accumulation $v$, since
$\lvert z_n\rvert \le \lvert z_n - v\rvert + \lvert v\rvert$. Compact ⇒ closed: a point
$v$ of the closure is the limit of some $z_n \in S$; a point of accumulation of $\{z_n\}$
in $S$ must be $v$. Closed and bounded ⇒ compact: given $z_n = x_n + iy_n$ in $S$, use
**Bolzano–Weierstrass** twice, first on $\{x_n\}$, then on the imaginary parts of the
resulting subsequence. The sub-subsequence converges to some $a + ib$, which lies in $S$
because $S$ is closed. -/
theorem isCompactSet_iff (S : Set C) : IsCompactSet S ↔ IsClosedSet S ∧ IsBoundedSet S := by
  constructor
  · intro hS
    constructor
    · -- closed
      intro α hα
      obtain ⟨z, hzS, hz⟩ := ((isAdherent_iff S α).mpr (Or.inl hα)).exists_seq
      obtain ⟨v, hvS, hv⟩ := hS z hzS
      exact hv.eq_of_seqLim hz ▸ hvS
    · -- bounded
      by_contra hb
      have h' : ∀ n : ℕ, ∃ z ∈ S, (n : ℝ) < cabs z := by
        intro n
        by_contra hn
        push Not at hn
        exact hb ⟨n + 1, by positivity, fun z hz => (hn z hz).trans (by linarith)⟩
      choose z hzS hz using h'
      obtain ⟨v, -, hv⟩ := hS z hzS
      obtain ⟨N, hN⟩ := exists_nat_gt (cabs v + 1)
      obtain ⟨n, hn, hclose⟩ := hv 1 one_pos N
      have h1 := cabs_le_cabs_sub_add (z n) v
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith only [hz n, h1, h2, hN, hclose]
  · rintro ⟨hclosed, B, -, hbound⟩ z hzS
    have hre : ∀ n, |re (z n)| ≤ B := fun n => (abs_re_le_cabs _).trans (hbound _ (hzS n))
    obtain ⟨a, φ₁, hφ₁, ha⟩ := Reals.bolzano_weierstrass hre
    have him : ∀ k, |im (z (φ₁ k))| ≤ B :=
      fun k => (abs_im_le_cabs _).trans (hbound _ (hzS _))
    obtain ⟨b, φ₂, hφ₂, hb⟩ := Reals.bolzano_weierstrass him
    have hlim : SeqLim (z ∘ (φ₁ ∘ φ₂)) ((a : C) + (b : C) * i) :=
      seqLim_of_re_im (z := z ∘ (φ₁ ∘ φ₂)) (Reals.SeqTendsto.comp_strictMono ha hφ₂) hb
    refine ⟨_, mem_of_isAdherent hclosed ?_, isAccumPt_of_subseq (hφ₁.comp hφ₂) hlim⟩
    intro r hr
    obtain ⟨N, hN⟩ := hlim r hr
    exact ⟨_, hzS _, mem_disc.mpr (hN N le_rfl)⟩

/-! ## Theorems 4.2–4.5 (pp. 22–24) -/

/-- **Theorem 4.2.** Let $S$ be compact and $S_0 \supset S_1 \supset \cdots$ nonempty
closed subsets of $S$. Then some point lies in every $S_n$.

*Proof (Lang).* Pick $z_n \in S_n$; let $v$ be a point of accumulation. For each $n$,
infinitely many $z_m$ with $m \ge n$ lie in $S_m \subseteq S_n$ near $v$, so $v$ is
adherent to $S_n$, and $S_n$ is closed. -/
theorem IsCompactSet.nonempty_iInter {S : Set C} (hS : IsCompactSet S) {T : ℕ → Set C}
    (hTS : ∀ n, T n ⊆ S) (hT : ∀ n, IsClosedSet (T n)) (hne : ∀ n, (T n).Nonempty)
    (hmono : ∀ n, T (n + 1) ⊆ T n) : ∃ v, ∀ n, v ∈ T n := by
  choose z hz using hne
  obtain ⟨v, -, hv⟩ := hS z (fun n => hTS n (hz n))
  have anti : Antitone T := antitone_nat_of_succ_le hmono
  refine ⟨v, fun n => mem_of_isAdherent (hT n) fun r hr => ?_⟩
  obtain ⟨m, hm, hclose⟩ := hv r hr n
  exact ⟨z m, anti hm (hz m), hclose⟩

/-- **Theorem 4.3.** The image of a compact set under a continuous function is compact.

*Proof (Lang).* Given $w_n = f(z_n)$, a subsequence $z_{n_k}$ converges to some
$v \in S$, and by continuity $w_{n_k} = f(z_{n_k}) \to f(v)$. -/
theorem IsCompactSet.image {S : Set C} (hS : IsCompactSet S) {f : C → C}
    (hf : ContinuousOn' f S) : IsCompactSet (f '' S) := by
  intro w hw
  choose z hzS hzw using hw
  obtain ⟨v, hvS, hv⟩ := hS z hzS
  obtain ⟨φ, hφ, hlim⟩ := hv.exists_subseq
  have hfl := hlim.comp_continuousAt (hf v hvS) (fun k => hzS (φ k))
  refine ⟨f v, ⟨v, hvS, rfl⟩, isAccumPt_of_subseq hφ fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hfl ε hε
  exact ⟨N, fun k hk => by
    change cabs (w (φ k) - f v) < ε
    rw [← hzw]
    exact hN k hk⟩

/-- **Theorem 4.4.** A continuous real-valued function on a nonempty compact set has a
maximum.

*Proof (Lang).* The image $f(S)$ is compact (Theorem 4.3), hence closed and bounded
(Theorem 4.1). Let $b$ be its **least upper bound**. Then $b$ is adherent to $f(S)$, so
lies in $f(S)$ because $f(S)$ is closed.

Lang's compactness is about sets of complex numbers, so we view the real values
$f(z)$ as complex numbers. -/
theorem IsCompactSet.exists_max {S : Set C} (hS : IsCompactSet S) (hne : S.Nonempty)
    {f : C → ℝ} (hf : ContinuousOn' (fun z => (f z : C)) S) :
    ∃ v ∈ S, ∀ z ∈ S, f z ≤ f v := by
  obtain ⟨hclosed, B, -, hB⟩ := (isCompactSet_iff _).mp (hS.image hf)
  have hbdd : ∀ z ∈ S, f z ≤ B := fun z hz => by
    have h := hB _ ⟨z, hz, rfl⟩
    rw [cabs_ofReal] at h
    exact (le_abs_self _).trans h
  obtain ⟨b, hub, happrox⟩ := Reals.exists_lub (S := f '' S) (hne.image f)
    ⟨B, by rintro _ ⟨z, hz, rfl⟩; exact hbdd z hz⟩
  have hmem : (b : C) ∈ (fun z => (f z : C)) '' S := by
    apply mem_of_isAdherent hclosed
    intro r hr
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := happrox r hr
    refine ⟨(f z : C), ⟨z, hz, rfl⟩, ?_⟩
    rw [mem_disc, ← algebraMap.coe_sub, cabs_ofReal, abs_sub_lt_iff]
    have := hub _ ⟨z, hz, rfl⟩
    constructor <;> linarith only [this, hlt, hr]
  obtain ⟨v, hv, hvb⟩ := hmem
  have hfv : f v = b := ofReal_inj.mp hvb
  exact ⟨v, hv, fun z hz => hfv ▸ hub _ ⟨z, hz, rfl⟩⟩

/-- **Theorem 4.5.** A continuous function on a compact set is uniformly continuous:
given $\varepsilon$ there is $\delta$ such that $\lvert f(z) - f(w)\rvert < \varepsilon$
whenever $z, w \in S$ and $\lvert z - w\rvert < \delta$.

*Proof.* If not, there are $z_n, w_n \in S$ with $\lvert z_n - w_n\rvert < 1/(n+1)$ but
$\lvert f(z_n) - f(w_n)\rvert \ge \varepsilon$. Let $v$ be a point of accumulation of
$\{z_n\}$. For suitable large $n$, both $z_n$ and $w_n$ are close to $v$, so $f(z_n)$ and
$f(w_n)$ are both within $\varepsilon/2$ of $f(v)$, a contradiction. (Lang passes to
subsequences of both $\{z_n\}$ and $\{w_n\}$; working with $v$ directly is a little
shorter.) -/
theorem IsCompactSet.uniformContinuous {S : Set C} (hS : IsCompactSet S) {f : C → C}
    (hf : ContinuousOn' f S) :
    ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S, ∀ w ∈ S, cabs (z - w) < δ → cabs (f z - f w) < ε := by
  intro ε hε
  by_contra hno
  push Not at hno
  have h' : ∀ n : ℕ, ∃ z ∈ S, ∃ w ∈ S, cabs (z - w) < 1 / ((n : ℝ) + 1) ∧
      ε ≤ cabs (f z - f w) := fun n => hno _ (by positivity)
  choose z hzS w hwS hzw hfar using h'
  obtain ⟨v, hvS, hv⟩ := hS z hzS
  obtain ⟨δ, hδ, hfδ⟩ := hf v hvS (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨n, hn, hclose⟩ := hv (δ / 2) (half_pos hδ) K
  have hsmall : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
    gcongr
  have hw : cabs (w n - v) < δ := by
    have t := dist_triangle (w n) (z n) v
    rw [cabs_sub_comm (w n) (z n)] at t
    linarith only [t, hzw n, hsmall, hK, hclose]
  have hz1 := hfδ (z n) (hzS n) (by linarith only [hclose, hδ])
  have hw1 := hfδ (w n) (hwS n) hw
  have t := dist_triangle (f (z n)) (f v) (f (w n))
  rw [cabs_sub_comm (f v)] at t
  linarith only [t, hz1, hw1, hfar n]

/-! **Distances between sets** (p. 24). Lang defines $d(A, B)$ as the greatest lower
bound of $\lvert z - w\rvert$ for $z \in A$, $w \in B$, and leaves Theorems 4.6 and 4.7
(the distance is attained) as exercises. We will prove them when a later chapter first
needs them. -/

/-! ## Theorems 4.8 and 4.9: finite coverings (pp. 25–26) -/

/-- **Theorem 4.8.** A compact set is covered by finitely many open discs of any given
radius $r > 0$.

*Proof (Lang).* If not, choose $z_0 \in S$, then $z_1 \in S$ outside $D(z_0, r)$, then
$z_2$ outside $D(z_0, r) \cup D(z_1, r)$, and so on. Any two terms are at distance
$\ge r$, so no point $v$ can have two terms within $r/2$ of it: the sequence has no
point of accumulation. -/
theorem IsCompactSet.finite_disc_cover {S : Set C} (hS : IsCompactSet S) {r : ℝ}
    (hr : 0 < r) : ∃ F : Finset C, S ⊆ ⋃ c ∈ F, disc c r := by
  classical
  by_contra hno
  have h' : ∀ F : Finset C, ∃ w ∈ S, ∀ c ∈ F, w ∉ disc c r := by
    intro F
    obtain ⟨w, hwS, hw⟩ := Set.not_subset.mp fun h => hno ⟨F, h⟩
    exact ⟨w, hwS, fun c hc hwc => hw (Set.mem_iUnion₂.mpr ⟨c, hc, hwc⟩)⟩
  choose pick hpickS hpick using h'
  -- the centres chosen so far, and the next point
  let pts : ℕ → Finset C := fun n => Nat.rec ∅ (fun _ F => insert (pick F) F) n
  let z : ℕ → C := fun n => pick (pts n)
  have hmem : ∀ m k, m < k → z m ∈ pts k := by
    intro m k hmk
    induction k with
    | zero => omega
    | succ k ih =>
      change z m ∈ insert (pick (pts k)) (pts k)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with h | h
      · exact Finset.mem_insert_of_mem (ih h)
      · rw [h]
        exact Finset.mem_insert_self _ _
  obtain ⟨v, -, hv⟩ := hS z (fun n => hpickS _)
  obtain ⟨m, -, hm⟩ := hv (r / 2) (half_pos hr) 0
  obtain ⟨k, hk, hk'⟩ := hv (r / 2) (half_pos hr) (m + 1)
  apply hpick (pts k) (z m) (hmem m k (by omega))
  rw [mem_disc]
  have t := dist_triangle (z k) v (z m)
  rw [cabs_sub_comm v] at t
  linarith only [t, hm, hk']

/-- **Theorem 4.9 (Heine–Borel).** Every open covering of a compact set has a finite
subcovering.

*Proof (Lang).* Suppose not. For each $n$, cover $S$ by finitely many discs of radius
$1/(n+1)$ (Theorem 4.8); one of them, $D_n$, must meet $S$ in a set not covered by
finitely many $U_i$. Pick $z_n \in D_n \cap S$ and a point of accumulation $w$, with
$w \in U_{i_0}$ and $D(w, \rho) \subseteq U_{i_0}$. For large $n$ with $z_n$ near $w$,
every point of $D_n$ is within $3/(N+1) < \rho$ of $w$, so $D_n \subseteq U_{i_0}$: one
set covers $D_n \cap S$ after all. (Lang writes $2/N$ here; with his choices the bound
is $1/N$ plus the diameter $2/n$ of $D_n$, so we take $3/(N+1) < \rho$.) -/
theorem IsCompactSet.finite_subcover {S : Set C} (hS : IsCompactSet S) {ι : Type*}
    (U : ι → Set C) (hU : ∀ i, IsOpenSet (U i)) (hcover : S ⊆ ⋃ i, U i) :
    ∃ F : Finset ι, S ⊆ ⋃ i ∈ F, U i := by
  classical
  by_contra hno
  -- for each n, some disc of radius 1/(n+1) meets S in a set with no finite subcovering
  have step : ∀ n : ℕ, ∃ c : C,
      ¬ ∃ F : Finset ι, disc c (1 / ((n : ℝ) + 1)) ∩ S ⊆ ⋃ i ∈ F, U i := by
    intro n
    obtain ⟨G, hG⟩ := hS.finite_disc_cover (r := 1 / ((n : ℝ) + 1)) (by positivity)
    by_contra hall
    have hall' : ∀ c : C, ∃ F : Finset ι, disc c (1 / ((n : ℝ) + 1)) ∩ S ⊆ ⋃ i ∈ F, U i :=
      fun c => by
        by_contra h
        exact hall ⟨c, h⟩
    choose F hF using hall'
    apply hno
    refine ⟨G.biUnion F, fun z hz => ?_⟩
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp (hG hz)
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hF c ⟨hzc, hz⟩)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨c, hc, hi⟩, hzi⟩
  choose c hc using step
  have hz : ∀ n, ∃ z, z ∈ disc (c n) (1 / ((n : ℝ) + 1)) ∩ S := by
    intro n
    by_contra he
    push Not at he
    exact hc n ⟨∅, fun z hz => absurd hz (he z)⟩
  choose z hzD using hz
  obtain ⟨w, hwS, hw⟩ := hS z (fun n => (hzD n).2)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcover hwS)
  obtain ⟨ρ, hρ, hρU⟩ := hU i₀ w hi₀
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ρ / 3)
  obtain ⟨n, hn, hzw⟩ := hw (1 / ((N : ℝ) + 1)) (by positivity) N
  apply hc n
  refine ⟨{i₀}, fun p hp => ?_⟩
  have hsmall : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    gcongr
  have h1 := mem_disc.mp hp.1
  have h2 := mem_disc.mp (hzD n).1
  have hpw : cabs (p - w) < ρ := by
    have t1 := dist_triangle p (c n) w
    have t2 := dist_triangle (c n) (z n) w
    rw [cabs_sub_comm (c n) (z n)] at t2
    linarith only [t1, t2, h1, h2, hzw, hsmall, hN]
  exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self _, hρU (mem_disc.mpr hpw)⟩

end LangComplex

end Nancago.Lang.ComplexAnalysis.Ch01

end
