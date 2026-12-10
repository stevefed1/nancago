module

public import Nancago.Lang.ComplexAnalysis.Ch01.S04_LimitsAndCompactSets

/-!
# Chapter I, §5. Complex Differentiability

*Lang, Complex Analysis, pp. 27–31.*

Lang defines the derivative of a complex function exactly as in calculus, as the limit
of the Newton quotient $\bigl(f(z+h) - f(z)\bigr)/h$, and says that "the usual proofs of
a first course in calculus [...] are valid for complex differentiability". We follow him
and run through them again: sum, product, quotient and chain rules.

**What this section needs.** Only the algebra of $\mathbb C$ (§1) and the definition of a
limit (§4). No calculus, and not even the completeness of $\mathbb R$: every limit here
is computed from limits we already know, never shown to exist from nothing.

**The rules for limits.** In §4 Lang says "we have the rules for limits of sums,
products, quotients as in calculus". This section is where they are needed, so they are
proved here first (sums, products, $1/w$ near $w_0 \neq 0$, and substituting one limit
into a continuous function). They are the real work; the differentiation rules then
follow quickly.

**Conventions.** Lang takes $f$ on an open set $U$, and $h$ small enough that
$z + h \in U$. A Lean function `f : C → C` is defined everywhere, and the limit as
$h \to 0$ only looks at small $h$, so we let $h$ range over all $h \neq 0$: since $U$ is
open, a disc around $z$ lies inside $U$, and what $f$ does outside $U$ cannot matter.
We write $1/w$ as `inv w` (§1), because Lang's axioms give $\mathbb C$ an inverse but we
never declared it a field. And we use a relation, "$f$ has derivative $a$ at $z$", rather
than a function $f'$; the derivative is unique (`HasDeriv.unique`), so this is the same
thing.

| Lang | here |
|---|---|
| $f'(z) = a$ | `HasDeriv f z a` |
| $f$ differentiable at $z$ | `∃ a, HasDeriv f z a` |
| $f$ holomorphic on $U$ | `Holomorphic f U` |
| $1/w$ | `inv w` |
| holomorphic isomorphism $f : U \to V$ with inverse $g$ | `IsHolomorphicIso f g U V` |
-/

@[expose] public section

open scoped algebraMap

namespace Nancago.Lang.ComplexAnalysis.Ch01

namespace LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-! ## Appendix: the absolute value of $1/w$, and zero divisors

Facts that Lang uses in this section without comment; each follows from §1. Lean needs
them before their first use, so they come first in the source file; on this page they
are moved to the end. -/

theorem cabs_one : cabs (1 : C) = 1 := by
  have h := cabs_ofReal (C := C) 1
  rwa [algebraMap.coe_one, abs_one] at h

/-- $\lvert 1/w\rvert = 1/\lvert w\rvert$, because
$\lvert 1/w\rvert\,\lvert w\rvert = \lvert (1/w) w\rvert = 1$. -/
theorem cabs_inv {w : C} (hw : w ≠ 0) : cabs (inv w) = (cabs w)⁻¹ := by
  have h : cabs (inv w) * cabs w = 1 := by rw [← cabs_mul, inv_mul hw, cabs_one]
  exact eq_inv_of_mul_eq_one_left h

/-- $\mathbb C$ has no zero divisors: if $v, w \neq 0$ then
$\lvert vw\rvert = \lvert v\rvert\lvert w\rvert \neq 0$. -/
theorem mul_ne_zero' {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) : v * w ≠ 0 := by
  intro h
  have h' : cabs v * cabs w = 0 := by rw [← cabs_mul, h, cabs_zero]
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact hv (eq_zero_of_cabs_eq_zero h0)
  · exact hw (eq_zero_of_cabs_eq_zero h0)

theorem pow_ne_zero' {w : C} (n : ℕ) (hw : w ≠ 0) : w ^ n ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact zero_ne_one'.symm
  | succ n ih =>
    rw [pow_succ]
    exact mul_ne_zero' ih hw

theorem inv_ne_zero {w : C} (hw : w ≠ 0) : inv w ≠ 0 := by
  intro h
  have := inv_mul hw
  rw [h, zero_mul] at this
  exact zero_ne_one' this

/-- $1/v - 1/w = (w - v)/(vw)$. -/
theorem inv_sub_inv {v w : C} (hv : v ≠ 0) (hw : w ≠ 0) :
    inv v - inv w = (w - v) * (inv v * inv w) := by
  calc inv v - inv w = inv v * (w * inv w) - (v * inv v) * inv w := by
        rw [mul_inv hw, mul_inv hv]; ring
    _ = (w - v) * (inv v * inv w) := by ring

/-! ## The rules for limits (§4, p. 20)

Throughout, $S$ is a set and $\alpha$ a point, and $\lim$ means $\lim_{z\to\alpha,\,z\in S}$,
as in §4 (`HasLimit f S α w`). -/

/-- A constant has itself as its limit. -/
theorem HasLimit.const (S : Set C) (α c : C) : HasLimit (fun _ => c) S α c := by
  intro ε hε
  refine ⟨1, one_pos, fun z _ _ => ?_⟩
  rw [sub_self, cabs_zero]
  exact hε

/-- $\lim_{z\to\alpha} z = \alpha$: take $\delta = \varepsilon$. -/
theorem HasLimit.id (S : Set C) (α : C) : HasLimit (fun z => z) S α α :=
  fun ε hε => ⟨ε, hε, fun _ _ hz => hz⟩

/-- A limit over $S$ is also a limit over any smaller set $T \subseteq S$. -/
theorem HasLimit.mono {f : C → C} {S T : Set C} {α w : C} (h : HasLimit f S α w)
    (hTS : T ⊆ S) : HasLimit f T α w := by
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := h ε hε
  exact ⟨δ, hδ, fun z hz hzα => hf z (hTS hz) hzα⟩

/-- **Only values near $\alpha$ matter.** If $f = g$ on $S$ near $\alpha$ (within some
$r > 0$), they have the same limits. -/
theorem HasLimit.congr {f g : C → C} {S : Set C} {α w : C} (h : HasLimit f S α w)
    {r : ℝ} (hr : 0 < r) (hfg : ∀ z ∈ S, cabs (z - α) < r → f z = g z) :
    HasLimit g S α w := by
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := h ε hε
  refine ⟨min δ r, lt_min hδ hr, fun z hz hzα => ?_⟩
  rw [← hfg z hz (hzα.trans_le (min_le_right _ _))]
  exact hf z hz (hzα.trans_le (min_le_left _ _))

/-- **Limit of a sum** $= $ sum of the limits: the same $\varepsilon/2$ argument as for
sequences (`SeqLim.add`). -/
theorem HasLimit.add {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v)
    (hg : HasLimit g S α w) : HasLimit (fun z => f z + g z) S α (v + w) := by
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ', hδ', hg⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ δ', lt_min hδ hδ', fun z hz hzα => ?_⟩
  have h1 := hf z hz (hzα.trans_le (min_le_left _ _))
  have h2 := hg z hz (hzα.trans_le (min_le_right _ _))
  have := triangle (f z - v) (g z - w)
  rw [show f z - v + (g z - w) = f z + g z - (v + w) by ring] at this
  linarith only [this, h1, h2]

/-- **Limit of a product** $= $ product of the limits.

*Proof.* Write
$$f(z)g(z) - vw = \bigl(f(z) - v\bigr)g(z) + v\bigl(g(z) - w\bigr).$$
Near $\alpha$, $\lvert g(z)\rvert \le \lvert w\rvert + 1$ (take $\varepsilon = 1$ in the
limit of $g$). So if $\lvert f(z) - v\rvert < \varepsilon / 2(\lvert w\rvert + 1)$ and
$\lvert g(z) - w\rvert < \varepsilon / 2(\lvert v\rvert + 1)$, both terms are less than
$\varepsilon/2$. -/
theorem HasLimit.mul {f g : C → C} {S : Set C} {α v w : C} (hf : HasLimit f S α v)
    (hg : HasLimit g S α w) : HasLimit (fun z => f z * g z) S α (v * w) := by
  intro ε hε
  have hv : 0 < cabs v + 1 := by linarith only [cabs_nonneg v]
  have hw : 0 < cabs w + 1 := by linarith only [cabs_nonneg w]
  obtain ⟨δ₁, hδ₁, hg1⟩ := hg 1 one_pos
  obtain ⟨δ₂, hδ₂, hf2⟩ := hf (ε / (2 * (cabs w + 1))) (by positivity)
  obtain ⟨δ₃, hδ₃, hg3⟩ := hg (ε / (2 * (cabs v + 1))) (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun z hz hzα => ?_⟩
  have h1 := hg1 z hz (hzα.trans_le (min_le_left _ _))
  have h2 := hf2 z hz (hzα.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := hg3 z hz (hzα.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  -- near α, |g z| ≤ |w| + 1
  have hgz : cabs (g z) ≤ cabs w + 1 := by
    have := cabs_le_cabs_sub_add (g z) w
    linarith only [this, h1]
  have first : cabs ((f z - v) * g z) ≤ ε / 2 := by
    rw [cabs_mul]
    calc cabs (f z - v) * cabs (g z)
        ≤ ε / (2 * (cabs w + 1)) * (cabs w + 1) := by
          gcongr
          exact cabs_nonneg _
      _ = ε / 2 := by field_simp
  have second : cabs (v * (g z - w)) < ε / 2 := by
    rw [cabs_mul]
    calc cabs v * cabs (g z - w)
        ≤ (cabs v + 1) * cabs (g z - w) := by
          gcongr
          · exact cabs_nonneg _
          · linarith only
      _ < (cabs v + 1) * (ε / (2 * (cabs v + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  have := triangle ((f z - v) * g z) (v * (g z - w))
  rw [show (f z - v) * g z + v * (g z - w) = f z * g z - v * w by ring] at this
  linarith only [this, first, second]

/-- **$1/w$ is continuous** at every $w_0 \neq 0$.

*Proof.* If $\lvert w - w_0\rvert < \lvert w_0\rvert/2$ then
$\lvert w\rvert > \lvert w_0\rvert/2$, so
$$\left\lvert \frac1w - \frac1{w_0}\right\rvert = \frac{\lvert w_0 - w\rvert}{\lvert w\rvert
\lvert w_0\rvert} < \frac{2\lvert w - w_0\rvert}{\lvert w_0\rvert^2},$$
which is less than $\varepsilon$ once $\lvert w - w_0\rvert < \varepsilon\lvert w_0\rvert^2/2$. -/
theorem continuousAt_inv {w₀ : C} (hw₀ : w₀ ≠ 0) (S : Set C) :
    ContinuousAt' inv S w₀ := by
  intro ε hε
  have hpos : 0 < cabs w₀ := by
    rcases (cabs_nonneg w₀).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_cabs_eq_zero h.symm) hw₀
  refine ⟨min (cabs w₀ / 2) (ε * cabs w₀ ^ 2 / 2), lt_min (by positivity) (by positivity),
    fun w _ hw => ?_⟩
  have hw1 := hw.trans_le (min_le_left _ _)
  have hw2 := hw.trans_le (min_le_right _ _)
  -- |w| > |w₀|/2, so in particular w ≠ 0
  have hbig : cabs w₀ / 2 < cabs w := by
    have := cabs_le_cabs_sub_add w₀ w
    rw [cabs_sub_comm] at this
    linarith only [this, hw1]
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [cabs_zero] at hbig
    linarith only [hbig, hpos]
  rw [inv_sub_inv hw0 hw₀, cabs_mul, cabs_mul, cabs_inv hw0, cabs_inv hw₀, cabs_sub_comm]
  calc cabs (w - w₀) * ((cabs w)⁻¹ * (cabs w₀)⁻¹)
      ≤ cabs (w - w₀) * ((cabs w₀ / 2)⁻¹ * (cabs w₀)⁻¹) := by
        gcongr
        exact cabs_nonneg _
    _ = cabs (w - w₀) * 2 / cabs w₀ ^ 2 := by field_simp
    _ < ε * cabs w₀ ^ 2 / 2 * 2 / cabs w₀ ^ 2 := by gcongr
    _ = ε := by field_simp

/-- **Substituting a limit into a continuous function.** If $f(z) \to v$ as
$z \to \alpha$ and $g$ is continuous at $v$, then $g(f(z)) \to g(v)$. -/
theorem HasLimit.comp_continuousAt {f g : C → C} {S T : Set C} {α v : C}
    (hf : HasLimit f S α v) (hg : ContinuousAt' g T v) (hST : ∀ z ∈ S, f z ∈ T) :
    HasLimit (fun z => g (f z)) S α (g v) := by
  intro ε hε
  obtain ⟨η, hη, hgη⟩ := hg ε hε
  obtain ⟨δ, hδ, hfδ⟩ := hf η hη
  exact ⟨δ, hδ, fun z hz hzα => hgη (f z) (hST z hz) (hfδ z hz hzα)⟩

/-- **Limit of a quotient.** If $g(z) \to w \neq 0$ then $1/g(z) \to 1/w$. -/
theorem HasLimit.recip {g : C → C} {S : Set C} {α w : C} (hg : HasLimit g S α w)
    (hw : w ≠ 0) : HasLimit (fun z => inv (g z)) S α (inv w) :=
  hg.comp_continuousAt (continuousAt_inv hw Set.univ) (fun _ _ => Set.mem_univ _)

/-- A limit is unique, provided $\alpha$ is adherent to $S$ (otherwise there is nothing to
approach $\alpha$ through): the argument of `SeqLim.unique`. -/
theorem HasLimit.unique {f : C → C} {S : Set C} {α v w : C} (hα : IsAdherent S α)
    (hv : HasLimit f S α v) (hw : HasLimit f S α w) : v = w := by
  by_contra hne
  have hpos : 0 < cabs (v - w) := by
    rcases (cabs_nonneg (v - w)).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (sub_eq_zero.mp (eq_zero_of_cabs_eq_zero heq.symm)) hne
  obtain ⟨δ, hδ, hfv⟩ := hv _ (half_pos hpos)
  obtain ⟨δ', hδ', hfw⟩ := hw _ (half_pos hpos)
  obtain ⟨z, hz, hzα⟩ := hα (min δ δ') (lt_min hδ hδ')
  rw [mem_disc] at hzα
  have h1 := hfv z hz (hzα.trans_le (min_le_left _ _))
  have h2 := hfw z hz (hzα.trans_le (min_le_right _ _))
  have := dist_triangle v (f z) w
  rw [cabs_sub_comm v (f z)] at this
  linarith only [this, h1, h2]

/-! ## The derivative (p. 27) -/

/-- The **Newton quotient** $\bigl(f(z+h) - f(z)\bigr)/h$. -/
noncomputable def newtonQuot (f : C → C) (z h : C) : C := (f (z + h) - f z) * inv h

/-- $f'(z) = a$: the Newton quotient tends to $a$ as $h \to 0$, $h \neq 0$. -/
def HasDeriv (f : C → C) (z a : C) : Prop := HasLimit (newtonQuot f z) {h | h ≠ 0} 0 a

/-- $0$ is adherent to the nonzero numbers: $h = r/2$ is a nonzero point in $D(0, r)$. So
there is something to approach $0$ through. -/
theorem isAdherent_ne_zero : IsAdherent {h : C | h ≠ 0} 0 := by
  intro r hr
  refine ⟨((r / 2 : ℝ) : C), fun h => ?_, ?_⟩
  · have : r / 2 = 0 := ofReal_inj.mp (h.trans (algebraMap.coe_zero (R := ℝ)).symm)
    linarith only [this, hr]
  · rw [mem_disc, sub_zero, cabs_ofReal, abs_of_pos (half_pos hr)]
    exact half_lt_self hr

/-- The derivative is unique, so Lang can write $f'(z)$ for it. -/
theorem HasDeriv.unique {f : C → C} {z a b : C} (ha : HasDeriv f z a) (hb : HasDeriv f z b) :
    a = b :=
  HasLimit.unique isAdherent_ne_zero ha hb

/-- Undoing the division: $f(z+h) = f(z) + \text{(Newton quotient)}\cdot h$ for
$h \neq 0$. -/
theorem newtonQuot_mul {f : C → C} {z h : C} (hh : h ≠ 0) :
    f (z + h) = f z + newtonQuot f z h * h := by
  rw [newtonQuot, mul_assoc, inv_mul hh]
  ring

/-- **Differentiable implies continuous** (p. 27), in the form "$f(z+h) \to f(z)$ as
$h \to 0$".

*Proof (Lang).* For $h \neq 0$,
$$f(z+h) - f(z) = \frac{f(z+h) - f(z)}{h}\cdot h,$$
and the limit of a product is the product of the limits, $f'(z) \cdot 0 = 0$. At $h = 0$
there is nothing to prove. -/
theorem HasDeriv.tendsto {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) :
    HasLimit (fun h => f (z + h)) S 0 (f z) := by
  -- the limit over h ≠ 0
  have prod : HasLimit (fun h => newtonQuot f z h * h) {h | h ≠ 0} 0 (a * 0) :=
    hf.mul (HasLimit.id _ _)
  have sum := (HasLimit.const {h : C | h ≠ 0} 0 (f z)).add prod
  rw [mul_zero, add_zero] at sum
  -- and at h = 0 there is nothing to prove
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := sum ε hε
  refine ⟨δ, hδ, fun h _ hh => ?_⟩
  dsimp only
  by_cases h0 : h = 0
  · rw [h0, add_zero, sub_self, cabs_zero]
    exact hε
  · rw [newtonQuot_mul h0 (f := f)]
    exact hfδ h h0 hh

/-- The same, in the form of §4: $f$ is continuous at $z$. -/
theorem HasDeriv.continuousAt {f : C → C} {z a : C} (hf : HasDeriv f z a) (S : Set C) :
    ContinuousAt' f S z := by
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := hf.tendsto Set.univ ε hε
  refine ⟨δ, hδ, fun w _ hw => ?_⟩
  have := hfδ (w - z) (Set.mem_univ _) (by rwa [sub_zero])
  dsimp only at this
  rwa [add_sub_cancel] at this

/-! ## Sums, products and quotients (pp. 27–28)

From now on, $f$ and $g$ are differentiable at $z$, with $f'(z) = a$ and $g'(z) = b$. -/

/-- **Sum.** $(f+g)'(z) = f'(z) + g'(z)$: "immediate from the theorem that the limit of a
sum is the sum of the limits", since the Newton quotient of $f + g$ is the sum of theirs. -/
theorem HasDeriv.add {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) :
    HasDeriv (fun w => f w + g w) z (a + b) := by
  have sum := HasLimit.add hf hg
  refine sum.congr one_pos fun h _ _ => ?_
  rw [newtonQuot, newtonQuot, newtonQuot]
  ring

/-- **Product.** $(fg)'(z) = f'(z)g(z) + f(z)g'(z)$.

*Proof (Lang).* Write the numerator of the Newton quotient as
$$f(z+h)g(z+h) - f(z)g(z+h) + f(z)g(z+h) - f(z)g(z),$$
so the Newton quotient of $fg$ is
$$\frac{f(z+h) - f(z)}{h}\,g(z+h) + f(z)\,\frac{g(z+h) - g(z)}{h}.$$
Take limits, using $g(z+h) \to g(z)$ (`HasDeriv.tendsto`). -/
theorem HasDeriv.mul {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b) :
    HasDeriv (fun w => f w * g w) z (a * g z + f z * b) := by
  have first := HasLimit.mul hf (hg.tendsto {h | h ≠ 0})
  have second := (HasLimit.const {h : C | h ≠ 0} 0 (f z)).mul hg
  refine (first.add second).congr one_pos fun h _ _ => ?_
  rw [newtonQuot, newtonQuot, newtonQuot]
  ring

/-- **The quotient $1/g$.** If $g(z) \neq 0$ then $(1/g)'(z) = -g'(z)/g(z)^2$.

*Proof (Lang).* We have
$$\frac{1}{h}\left(\frac{1}{g(z+h)} - \frac{1}{g(z)}\right)
= -\frac{g(z+h) - g(z)}{h}\cdot\frac{1}{g(z+h)g(z)}.$$
Take limits, using $g(z+h) \to g(z) \neq 0$. The identity needs $g(z+h) \neq 0$, which
is true for small $h$ since $g$ is continuous at $z$; only small $h$ matter
(`HasLimit.congr`). -/
theorem HasDeriv.recip {g : C → C} {z b : C} (hg : HasDeriv g z b) (hgz : g z ≠ 0) :
    HasDeriv (fun w => inv (g w)) z (-b * inv (g z ^ 2)) := by
  have cont := hg.tendsto {h | h ≠ 0}
  -- 1/(g(z+h)g(z)) → 1/g(z)²
  have denom : HasLimit (fun h => inv (g (z + h) * g z)) {h | h ≠ 0} 0 (inv (g z ^ 2)) := by
    have := (cont.mul (HasLimit.const _ _ (g z))).recip (by rw [← sq]; exact pow_ne_zero' 2 hgz)
    rwa [← sq] at this
  have lim := ((HasLimit.const {h : C | h ≠ 0} 0 (-1)).mul hg).mul denom
  rw [neg_one_mul] at lim
  -- for small h, g(z+h) ≠ 0
  have hpos : 0 < cabs (g z) := by
    rcases (cabs_nonneg (g z)).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_cabs_eq_zero h.symm) hgz
  obtain ⟨δ, hδ, hδg⟩ := hg.tendsto Set.univ (cabs (g z)) hpos
  refine lim.congr hδ fun h hh hhδ => ?_
  have hgh : g (z + h) ≠ 0 := by
    intro h0
    have := hδg h (Set.mem_univ _) hhδ
    dsimp only at this
    rw [h0, zero_sub, cabs_neg] at this
    exact lt_irrefl _ this
  -- the algebra: both sides are -(g(z+h) - g(z))/h · 1/(g(z+h)g(z))
  have hprod : g (z + h) * g z ≠ 0 := mul_ne_zero' hgh hgz
  rw [newtonQuot, newtonQuot, inv_sub_inv hgh hgz]
  have key : inv (g (z + h)) * inv (g z) = inv (g (z + h) * g z) := by
    apply eq_inv
    calc g (z + h) * g z * (inv (g (z + h)) * inv (g z))
        = (g (z + h) * inv (g (z + h))) * (g z * inv (g z)) := by ring
      _ = 1 := by rw [mul_inv hgh, mul_inv hgz, one_mul]
  rw [key]
  ring

/-- **Quotient.** If $g(z) \neq 0$ then
$(f/g)'(z) = \bigl(g(z)f'(z) - f(z)g'(z)\bigr)/g(z)^2$: write $f/g = f \cdot (1/g)$ and use
the rules for a product and for $1/g$. -/
theorem HasDeriv.div {f g : C → C} {z a b : C} (hf : HasDeriv f z a) (hg : HasDeriv g z b)
    (hgz : g z ≠ 0) :
    HasDeriv (fun w => f w * inv (g w)) z ((g z * a - f z * b) * inv (g z ^ 2)) := by
  have h := hf.mul (hg.recip hgz)
  have hsq : inv (g z) = g z * inv (g z ^ 2) := by
    symm
    apply eq_inv
    calc g z * (g z * inv (g z ^ 2)) = g z ^ 2 * inv (g z ^ 2) := by ring
      _ = 1 := mul_inv (pow_ne_zero' 2 hgz)
  rw [hsq] at h
  convert h using 1
  ring

/-! ## Examples (pp. 28–29) -/

/-- $\dfrac{d}{dz}c = 0$. -/
theorem hasDeriv_const (c z : C) : HasDeriv (fun _ => c) z 0 := by
  refine (HasLimit.const _ _ 0).congr one_pos fun h _ _ => ?_
  rw [newtonQuot, sub_self, zero_mul]

/-- $\dfrac{d}{dz}z = 1$: the Newton quotient is $h/h = 1$. -/
theorem hasDeriv_id (z : C) : HasDeriv (fun w => w) z 1 := by
  refine (HasLimit.const _ _ 1).congr one_pos fun h hh _ => ?_
  rw [newtonQuot, add_sub_cancel_left, mul_inv hh]

/-- **Powers.** $\dfrac{d}{dz}z^n = nz^{n-1}$, "from the formula for a product and induction". -/
theorem hasDeriv_pow (n : ℕ) (z : C) : HasDeriv (fun w => w ^ n) z (n * z ^ (n - 1)) := by
  induction n with
  | zero =>
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using hasDeriv_const (1 : C) z
  | succ n ih =>
    have h := ih.mul (hasDeriv_id z)
    simp only [← pow_succ] at h
    convert h using 1
    -- (n+1) z^n = n z^(n-1) · z + z^n
    rw [Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      push_cast
      ring

/-- "The rule for a quotient also shows that this formula remains valid when $n$ is a
negative integer": $\dfrac{d}{dz}z^{-n} = -nz^{-n-1}$ for $z \neq 0$. -/
theorem hasDeriv_inv_pow (n : ℕ) {z : C} (hz : z ≠ 0) :
    HasDeriv (fun w => inv (w ^ n)) z (-n * inv (z ^ (n + 1))) := by
  have h := (hasDeriv_pow n z).recip (pow_ne_zero' n hz)
  convert h using 1
  -- n z^(n-1) / z^(2n) = n / z^(n+1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    simp only [zero_add, Nat.add_sub_cancel]
    rw [neg_mul, neg_mul, mul_assoc]
    congr 2
    -- 1/z^(m+2) = z^m / (z^(m+1))²
    symm
    apply eq_inv
    calc z ^ (m + 1 + 1) * (z ^ m * inv ((z ^ (m + 1)) ^ 2))
        = z ^ (2 * m + 2) * inv ((z ^ (m + 1)) ^ 2) := by ring
      _ = (z ^ (m + 1)) ^ 2 * inv ((z ^ (m + 1)) ^ 2) := by ring
      _ = 1 := mul_inv (pow_ne_zero' 2 (pow_ne_zero' (m + 1) hz))

/-- **Example.** The derivative of $z^2/(2z - 1)$ is
$$\frac{(2z-1)2z - 2z^2}{(2z-1)^2},$$
valid wherever $2z - 1 \neq 0$. -/
example (z : C) (hz : 2 * z - 1 ≠ 0) :
    HasDeriv (fun w => w ^ 2 * inv (2 * w - 1)) z
      (((2 * z - 1) * (2 * z) - 2 * z ^ 2) * inv ((2 * z - 1) ^ 2)) := by
  have num : HasDeriv (fun w => w ^ 2) z (2 * z) := by
    convert hasDeriv_pow 2 z using 1
    norm_num
  have den : HasDeriv (fun w => 2 * w - 1) z 2 := by
    convert ((hasDeriv_const 2 z).mul (hasDeriv_id z)).add (hasDeriv_const (-1) z) using 1
    · ext w
      ring
    · ring
  have := HasDeriv.div num den hz
  convert this using 2
  ring

/-! More generally, a quotient of polynomials $P(z)/Q(z)$ is differentiable wherever
$Q(z) \neq 0$. A polynomial is built from constants and $z$ by sums and products, so its
derivative exists by the rules above; we use Mathlib's polynomials, which come with the
formal derivative $P'$. -/

/-- **Polynomials.** Every polynomial is differentiable, with derivative its formal derivative
$P'$. -/
theorem hasDeriv_polynomial (P : Polynomial C) (z : C) :
    HasDeriv (fun w => P.eval w) z (P.derivative.eval z) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval_add, Polynomial.derivative_add] using hP.add hQ
  | monomial n c =>
    have h := (hasDeriv_const c z).mul (hasDeriv_pow n z)
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    convert h using 1
    ring

/-- **Rational functions.** $P/Q$ is differentiable at every $z$ with $Q(z) \neq 0$. -/
theorem differentiable_rational (P Q : Polynomial C) {z : C} (hQ : Q.eval z ≠ 0) :
    ∃ a, HasDeriv (fun w => P.eval w * inv (Q.eval w)) z a :=
  ⟨_, (hasDeriv_polynomial P z).div (hasDeriv_polynomial Q z) hQ⟩

/-! ## The chain rule (pp. 29–30)

"Again the proof is the same as in calculus, and depends on expressing differentiability
by an equivalent property not involving denominators." -/

/-- **Differentiability without denominators.** $f'(z) = a$ if and only if there is a
function $\varphi$ with $\varphi(0) = 0$,
$$f(z+h) - f(z) = ah + h\varphi(h) \quad\text{for all } h, \qquad\text{and}\qquad
\lim_{h\to0}\varphi(h) = 0.$$

*Proof (Lang).* Given $f'(z) = a$, let $\varphi(h)$ be the Newton quotient minus $a$, and
$\varphi(0) = 0$. Conversely, dividing by $h$ shows that the Newton quotient is
$a + \varphi(h)$, which tends to $a$. -/
theorem hasDeriv_iff_exists_phi (f : C → C) (z a : C) :
    HasDeriv f z a ↔ ∃ φ : C → C, φ 0 = 0 ∧ (∀ h, f (z + h) - f z = a * h + h * φ h) ∧
      HasLimit φ Set.univ 0 0 := by
  classical
  constructor
  · intro hf
    refine ⟨fun h => if h = 0 then 0 else newtonQuot f z h - a, by simp only [↓reduceIte],
      fun h => ?_, ?_⟩
    · by_cases h0 : h = 0
      · rw [h0, add_zero, sub_self, mul_zero, zero_mul, add_zero]
      · simp only [h0, ↓reduceIte]
        rw [newtonQuot_mul h0 (f := f)]
        ring
    · intro ε hε
      obtain ⟨δ, hδ, hfδ⟩ := hf ε hε
      refine ⟨δ, hδ, fun h _ hh => ?_⟩
      by_cases h0 : h = 0
      · simp only [h0, ↓reduceIte, sub_self, cabs_zero]
        exact hε
      · simp only [h0, ↓reduceIte, sub_zero]
        exact hfδ h h0 hh
  · rintro ⟨φ, -, hφ, hlim⟩
    have := (HasLimit.const {h : C | h ≠ 0} 0 a).add (hlim.mono (Set.subset_univ _))
    rw [add_zero] at this
    refine this.congr one_pos fun h hh _ => ?_
    rw [newtonQuot, hφ h]
    calc a + φ h = (a * h + h * φ h) * inv h := by
          rw [add_mul, mul_assoc, mul_inv hh, mul_comm h, mul_assoc, mul_inv hh]; ring
      _ = _ := rfl

/-- **Chain rule.** If $f'(z)$ exists and $g'(w)$ exists at $w = f(z)$, then
$(g \circ f)'(z) = g'(f(z))\,f'(z)$.

*Proof (Lang).* Let $k = f(z+h) - f(z)$. By the previous theorem there is $\psi$ with
$\psi(k) \to 0$ and
$$g(w + k) - g(w) = g'(w)k + k\psi(k).$$
Dividing by $h$,
$$\frac{g(f(z+h)) - g(f(z))}{h} = g'(w)\,\frac{f(z+h) - f(z)}{h}
+ \frac{f(z+h) - f(z)}{h}\,\psi(k).$$
As $h \to 0$, $k \to 0$ by the continuity of $f$, so $\psi(k) \to 0$, and the right side
tends to $g'(w)f'(z)$. -/
theorem HasDeriv.comp {f g : C → C} {z a b : C} (hf : HasDeriv f z a)
    (hg : HasDeriv g (f z) b) : HasDeriv (fun w => g (f w)) z (b * a) := by
  obtain ⟨ψ, hψ0, hψ, hψlim⟩ := (hasDeriv_iff_exists_phi g (f z) b).mp hg
  -- k(h) → 0 as h → 0
  have hk : HasLimit (fun h => f (z + h) - f z) {h | h ≠ 0} 0 0 := by
    have := (hf.tendsto {h | h ≠ 0}).add (HasLimit.const {h : C | h ≠ 0} 0 (-f z))
    rw [add_neg_cancel] at this
    simpa only [sub_eq_add_neg] using this
  -- so ψ(k(h)) → ψ(0) = 0
  have hψc : ContinuousAt' ψ Set.univ 0 := by
    rw [ContinuousAt', hψ0]
    exact hψlim
  have hψk := hk.comp_continuousAt hψc (fun _ _ => Set.mem_univ _)
  rw [hψ0] at hψk
  have lim := ((HasLimit.const {h : C | h ≠ 0} 0 b).mul hf).add (HasLimit.mul hf hψk)
  rw [mul_zero, add_zero] at lim
  refine lim.congr one_pos fun h _ _ => ?_
  -- with k = f(z+h) - f(z): g(w + k) - g(w) = g'(w)k + kψ(k)
  have step : g (f (z + h)) - g (f z) =
      b * (f (z + h) - f z) + (f (z + h) - f z) * ψ (f (z + h) - f z) := by
    have := hψ (f (z + h) - f z)
    rwa [add_sub_cancel] at this
  rw [newtonQuot, newtonQuot, step]
  ring

/-! ## Holomorphic functions (pp. 30–31) -/

/-- $f$ is **holomorphic** on $U$ if it is differentiable at every point of $U$. (Lang
takes $U$ open; we state that separately where it is needed.) -/
def Holomorphic (f : C → C) (U : Set C) : Prop := ∀ z ∈ U, ∃ a, HasDeriv f z a

/-- A **holomorphic isomorphism** $f : U \to V$ between open sets: $f$ is holomorphic and
has a holomorphic inverse $g : V \to U$, that is, $g \circ f = \mathrm{id}_U$ and
$f \circ g = \mathrm{id}_V$. -/
def IsHolomorphicIso (f g : C → C) (U V : Set C) : Prop :=
  IsOpenSet U ∧ IsOpenSet V ∧ Holomorphic f U ∧ Holomorphic g V ∧
    (∀ z ∈ U, f z ∈ V) ∧ (∀ w ∈ V, g w ∈ U) ∧
    (∀ z ∈ U, g (f z) = z) ∧ (∀ w ∈ V, f (g w) = w)

/-- A **holomorphic automorphism** of $U$ is a holomorphic isomorphism of $U$ with
itself. -/
def IsHolomorphicAut (f g : C → C) (U : Set C) : Prop := IsHolomorphicIso f g U U

/-! An example that is not in Lang: $z \mapsto 1/z$ is a holomorphic automorphism of the
plane with $0$ removed, and is its own inverse. -/

/-- The nonzero numbers form an open set: the disc of radius $\lvert\alpha\rvert$ around
$\alpha \neq 0$ does not contain $0$. -/
theorem isOpenSet_ne_zero : IsOpenSet {z : C | z ≠ 0} := by
  intro α hα
  refine ⟨cabs α, ?_, fun z hz h0 => ?_⟩
  · rcases (cabs_nonneg α).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_cabs_eq_zero h.symm) hα
  · rw [mem_disc, h0, zero_sub, cabs_neg] at hz
    exact lt_irrefl _ hz

/-- $1/(1/z) = z$. -/
theorem inv_inv' {z : C} (hz : z ≠ 0) : inv (inv z) = z :=
  (eq_inv (inv_mul hz)).symm

theorem isHolomorphicAut_inv : IsHolomorphicAut inv inv {z : C | z ≠ 0} := by
  have hol : Holomorphic inv {z : C | z ≠ 0} := fun z hz =>
    ⟨_, (hasDeriv_id z).recip hz⟩
  exact ⟨isOpenSet_ne_zero, isOpenSet_ne_zero, hol, hol, fun _ hz => inv_ne_zero hz,
    fun _ hw => inv_ne_zero hw, fun _ hz => inv_inv' hz, fun _ hw => inv_inv' hw⟩

end LangComplex

/-! ## Mathlib's view

Mathlib's `HasDerivAt f a z` is defined differently: through the *Fréchet derivative*, a
linear map approximating $f$, and with limits expressed by *filters*. For functions of
one variable it says the same thing, and Mathlib proves it in the Newton-quotient form
(`hasDerivAt_iff_tendsto_slope_zero`). So on Mathlib's ℂ our `HasDeriv` is Mathlib's
`HasDerivAt`, and every rule above is a Mathlib theorem: `HasDerivAt.add`,
`HasDerivAt.mul`, `HasDerivAt.inv`, `HasDerivAt.div`, `HasDerivAt.comp`,
`hasDerivAt_pow`, `Polynomial.hasDerivAt`. Mathlib's word for "holomorphic on an open
set $U$" is `DifferentiableOn ℂ f U`. -/

namespace LangComplex

theorem inv_eq_inv {z : ℂ} (hz : z ≠ 0) : inv z = z⁻¹ :=
  (eq_inv (mul_inv_cancel₀ hz)).symm

theorem hasDeriv_iff (f : ℂ → ℂ) (z a : ℂ) : HasDeriv f z a ↔ HasDerivAt f a z := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ => ?_
  refine forall_congr' fun h => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, newtonQuot,
    cabs_eq, dist_eq_norm, smul_eq_mul]
  refine imp_congr_right fun hh => ?_
  rw [inv_eq_inv hh, mul_comm]

/-- So Lang's chain rule, proved from his axioms, gives Mathlib's. -/
example {f g : ℂ → ℂ} {z a b : ℂ} (hf : HasDerivAt f a z) (hg : HasDerivAt g b (f z)) :
    HasDerivAt (fun w => g (f w)) (b * a) z := by
  rw [← hasDeriv_iff] at hf hg ⊢
  exact hf.comp hg

end LangComplex

end Nancago.Lang.ComplexAnalysis.Ch01

end
