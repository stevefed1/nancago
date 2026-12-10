module

public import Nancago.Lang.ComplexAnalysis.Ch01.S07_AnglesUnderHolomorphicMaps

/-!
# Chapter II, §1. Formal Power Series

*Lang, Complex Analysis, pp. 37–46.*

Chapter II defines functions by power series, such as
$e^z = 1 + z + z^2/2! + \cdots$. Before asking where such a series converges (§2), Lang
learns to compute with power series *formally*: as sequences of coefficients, added,
multiplied, inverted and substituted into each other like polynomials, with no
convergence at all.

**What this section needs.** Nothing about $\mathbb C$ except its algebra. The sums,
products, compositions and congruences below work over any commutative ring `R`. Only
two results use more: the order of a product (no zero divisors, Ch. I §5) and the
inverse of a series (division by its constant term, Ch. I §1). Those are stated for
Lang's $\mathbb C$, the `LangComplex` of Ch. I.

**How we follow Lang.** A power series *is* its sequence of coefficients, exactly as Lang
says. He omits the proof that sums and products obey the usual laws ("just elementary
algebra"); we let Mathlib supply it, by checking that our sums and products have the
same coefficients as those of Mathlib's power series (see the appendix). Everything else
is Lang's argument, with one change of order: his congruences $f \equiv g \pmod{T^N}$
(p. 42) come before the inverse (p. 40), whose proof needs them where he says "it is
then easy to verify".

| Lang | here |
|---|---|
| $f = \sum a_n T^n$ | `f : FPS R`, with `f.coeff n` $= a_n$ |
| $aT^n$ | `single n a` |
| $T$ | `T` |
| $\alpha f$ | `α • f` |
| $\operatorname{ord} f = r$ | `HasOrder f r` |
| $1 + T + T^2 + \cdots$ | `geom` |
| $f \equiv g \pmod{T^N}$ | `f ≡ g [mod T^ N]` |
| $f \circ h$, or $f(h)$ | `f.comp h` |
| a polynomial $P$, and $P(h)$ | `P : R[X]` (Mathlib's polynomials), `P.evalAt h` |
-/

@[expose] public section

open scoped algebraMap Polynomial
open Finset

namespace Nancago.Lang.ComplexAnalysis.Ch02

/-! ## Power series as coefficients

Lang writes a power series as $\sum a_n T^n = a_0 + a_1 T + a_2 T^2 + \cdots$, and says
what is essential is the sequence of coefficients: the function $n \mapsto a_n$ from the
integers $\geq 0$. So that is the definition. The letter $T$ is "neutral": it is not a
number, and $f$ is not a function. -/

/-- **Formal power series** (p. 38): a sequence of coefficients $a_0, a_1, a_2, \dots$,
read as $\sum a_n T^n$. Two series are equal when all their coefficients are (`FPS.ext`).
-/
@[ext]
structure FPS (R : Type*) where
  /-- The coefficient $a_n$ of $T^n$. -/
  coeff : ℕ → R

namespace FPS

variable {R : Type*} [CommRing R]

/-- **A single term** (p. 38): $aT^n$ is the series whose $n$-th coefficient is $a$, all
others $0$. For instance $5T^3 = 0 + 0T + 0T^2 + 5T^3 + 0T^4 + \cdots$. -/
def single (n : ℕ) (a : R) : FPS R := ⟨fun k => if k = n then a else 0⟩

/-- The **zero** series: every coefficient is $0$ (p. 39). -/
def zero : FPS R := ⟨fun _ => 0⟩

/-- The **sum** (p. 38): $\sum a_n T^n + \sum b_n T^n = \sum c_n T^n$ with
$c_n = a_n + b_n$. -/
def add (f g : FPS R) : FPS R := ⟨fun n => f.coeff n + g.coeff n⟩

/-- The **product** (p. 38), as for polynomials: $fg = \sum d_n T^n$ with
$d_n = \sum_{k=0}^{n} a_k b_{n-k}$. -/
def mul (f g : FPS R) : FPS R :=
  ⟨fun n => ∑ k ∈ range (n + 1), f.coeff k * g.coeff (n - k)⟩

/-- A **number times a series** (p. 39): $\alpha f$ has $n$-th coefficient $\alpha a_n$. -/
def smul (α : R) (f : FPS R) : FPS R := ⟨fun n => α * f.coeff n⟩

/-! Lean writes these with the usual symbols. The constant $1$ is the single term
$1T^0$. -/

instance : Zero (FPS R) := ⟨zero⟩
instance : One (FPS R) := ⟨single 0 1⟩
instance : Add (FPS R) := ⟨add⟩
instance : Mul (FPS R) := ⟨mul⟩
instance : SMul R (FPS R) := ⟨smul⟩

theorem coeff_zero (n : ℕ) : (0 : FPS R).coeff n = 0 := rfl
theorem coeff_one (n : ℕ) : (1 : FPS R).coeff n = if n = 0 then 1 else 0 := rfl
theorem coeff_add (f g : FPS R) (n : ℕ) : (f + g).coeff n = f.coeff n + g.coeff n := rfl
theorem coeff_mul (f g : FPS R) (n : ℕ) :
    (f * g).coeff n = ∑ k ∈ range (n + 1), f.coeff k * g.coeff (n - k) := rfl
theorem coeff_smul (α : R) (f : FPS R) (n : ℕ) : (α • f).coeff n = α * f.coeff n := rfl
theorem coeff_single (n : ℕ) (a : R) (k : ℕ) :
    (single n a).coeff k = if k = n then a else 0 := rfl

/-! ## Appendix: the laws of arithmetic

"Just as for polynomials, one verifies that the sum and product are associative,
commutative, and distributive [...] We omit the proof, which is just elementary
algebra." Lean needs the proof, and Mathlib has it: Mathlib's power series `PowerSeries R`
satisfy these laws, and our sums and products have the same coefficients as Mathlib's.
So the map `toPS`, which sends our series to Mathlib's series with the same
coefficients, carries the laws over (`Function.Injective.commRing`).

To use that machinery, Lean also wants negation, subtraction, integer multiples, powers
and the integers as series; we define each coefficient by coefficient, except powers,
which are repeated products. -/

instance : Neg (FPS R) := ⟨fun f => ⟨fun n => -f.coeff n⟩⟩
instance : Sub (FPS R) := ⟨fun f g => ⟨fun n => f.coeff n - g.coeff n⟩⟩
instance : SMul ℕ (FPS R) := ⟨fun m f => ⟨fun n => m • f.coeff n⟩⟩
instance : SMul ℤ (FPS R) := ⟨fun m f => ⟨fun n => m • f.coeff n⟩⟩
instance : Pow (FPS R) ℕ := ⟨fun f m => npowRec m f⟩
instance : NatCast (FPS R) := ⟨fun m => single 0 (m : R)⟩
instance : IntCast (FPS R) := ⟨fun m => single 0 (m : R)⟩

theorem coeff_neg (f : FPS R) (n : ℕ) : (-f).coeff n = -f.coeff n := rfl
theorem coeff_sub (f g : FPS R) (n : ℕ) : (f - g).coeff n = f.coeff n - g.coeff n := rfl

/-- Our series as one of Mathlib's: the same coefficients. -/
noncomputable def toPS (f : FPS R) : PowerSeries R := PowerSeries.mk f.coeff

theorem coeff_toPS (f : FPS R) (n : ℕ) : PowerSeries.coeff n (toPS f) = f.coeff n :=
  PowerSeries.coeff_mk _ _

theorem toPS_injective : Function.Injective (toPS (R := R)) := fun f g h => by
  ext n
  rw [← coeff_toPS, h, coeff_toPS]

theorem toPS_single (n : ℕ) (a : R) : toPS (single n a) = PowerSeries.monomial n a := by
  ext k
  rw [coeff_toPS, coeff_single, PowerSeries.coeff_monomial]

theorem toPS_mul (f g : FPS R) : toPS (f * g) = toPS f * toPS g := by
  ext n
  rw [coeff_toPS, coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_toPS]

theorem toPS_pow (f : FPS R) (m : ℕ) : toPS (f ^ m) = toPS f ^ m := by
  induction m with
  | zero =>
    change toPS (single 0 1) = 1
    rw [toPS_single, PowerSeries.monomial_zero_eq_C_apply, map_one]
  | succ m ih =>
    change toPS (npowRec m f * f) = _
    rw [toPS_mul, pow_succ]
    exact congrArg (· * toPS f) ih

/-- The laws of arithmetic, carried over from Mathlib's power series. -/
noncomputable instance commRing : CommRing (FPS R) :=
  toPS_injective.commRing _
    (by ext n; rw [coeff_toPS]; exact (map_zero (PowerSeries.coeff n)).symm)
    (by rw [show (1 : FPS R) = single 0 1 from rfl, toPS_single,
      PowerSeries.monomial_zero_eq_C_apply, map_one])
    (fun f g => by ext n; simp only [coeff_toPS, map_add]; rfl)
    toPS_mul
    (fun f => by ext n; simp only [coeff_toPS, map_neg]; rfl)
    (fun f g => by ext n; simp only [coeff_toPS, map_sub]; rfl)
    (fun m f => by ext n; simp only [coeff_toPS, map_nsmul]; rfl)
    (fun m f => by ext n; simp only [coeff_toPS, map_zsmul]; rfl)
    toPS_pow
    (fun m => by
      rw [show (m : FPS R) = single 0 (m : R) from rfl, toPS_single,
        PowerSeries.monomial_zero_eq_C_apply, map_natCast])
    (fun m => by
      rw [show (m : FPS R) = single 0 (m : R) from rfl, toPS_single,
        PowerSeries.monomial_zero_eq_C_apply, map_intCast])

/-! ## Single terms, and the letter $T$

With products available, the single term $aT^n$ really is $a$ times the $n$-th power of
the series $T = 0 + 1T + 0T^2 + \cdots$, so Lang's notation means what it says. -/

/-- The letter $T$, as the series $1T^1$. -/
def T : FPS R := single 1 1

/-- Multiplying by a single term $aT^m$ moves every coefficient up by $m$ places and
multiplies it by $a$: in the product's sum $\sum_k$, only $k = m$ contributes. -/
theorem coeff_single_mul (m : ℕ) (a : R) (f : FPS R) (n : ℕ) :
    (single m a * f).coeff n = if m ≤ n then a * f.coeff (n - m) else 0 := by
  rw [coeff_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single m]
    · simp only [coeff_single, ↓reduceIte]
    · intro k _ hk
      simp only [coeff_single, hk, ↓reduceIte, zero_mul]
    · intro hm
      exact absurd (Finset.mem_range.mpr (by omega)) hm
  · apply Finset.sum_eq_zero
    intro k hk
    have : k ≠ m := by have := Finset.mem_range.mp hk; omega
    simp only [coeff_single, this, ↓reduceIte, zero_mul]

theorem single_mul_single (m n : ℕ) (a b : R) :
    single m a * single n b = single (m + n) (a * b) := by
  ext k
  rw [coeff_single_mul]
  simp only [coeff_single]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

theorem T_pow (m : ℕ) : (T : FPS R) ^ m = single m 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, ih, T, single_mul_single, mul_one]

/-- **Lang's notation for a single term** is honest: $aT^n$ is $a$ times $T^n$. -/
theorem single_eq_smul_T_pow (n : ℕ) (a : R) : single n a = a • T ^ n := by
  ext k
  rw [T_pow, coeff_smul, coeff_single, coeff_single]
  split_ifs <;> simp

/-- A number times a series is the product with the constant series. -/
theorem smul_eq_single_mul (a : R) (f : FPS R) : a • f = single 0 a * f := by
  ext n
  simp only [coeff_single_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero, coeff_smul]

/-- The coefficients of a finite sum of series are the sums of their coefficients. -/
theorem coeff_sum {ι : Type*} (s : Finset ι) (t : ι → FPS R) (n : ℕ) :
    (∑ i ∈ s, t i).coeff n = ∑ i ∈ s, (t i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, coeff_add, ih]

/-! ## The order

"Suppose a power series is of the form $f = a_rT^r + a_{r+1}T^{r+1} + \cdots$ and
$a_r \neq 0$. [...] Then we call $r$ the order of $f$." The zero series has no order.
As with the derivative in Ch. I §5, we use a relation, "$f$ has order $r$", rather than
a function `ord`; a nonzero series has exactly one order. -/

/-- **Order** (p. 39): $f$ has order $r$ when $a_r \neq 0$ and $a_n = 0$ for $n < r$. -/
def HasOrder (f : FPS R) (r : ℕ) : Prop := f.coeff r ≠ 0 ∧ ∀ n < r, f.coeff n = 0

theorem HasOrder.unique {f : FPS R} {r s : ℕ} (hr : HasOrder f r) (hs : HasOrder f s) :
    r = s := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hr.1 (hs.2 r h)
  · exact hs.1 (hr.2 s h)

/-- A nonzero series has an order: the first $n$ with $a_n \neq 0$. -/
theorem exists_hasOrder {f : FPS R} (hf : f ≠ 0) : ∃ r, HasOrder f r := by
  classical
  have h : ∃ n, f.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (FPS.ext (funext h))
  exact ⟨Nat.find h, Nat.find_spec h, fun n hn => by_contra fun h' => Nat.find_min h hn h'⟩

section OverC

open Nancago.Lang.ComplexAnalysis.Ch01 LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-- **The order of a product** (p. 39): $\operatorname{ord} fg = \operatorname{ord} f +
\operatorname{ord} g$. If $f = a_rT^r + \cdots$ and $g = b_sT^s + \cdots$, then
$fg = a_rb_sT^{r+s} + \text{higher terms}$, and $a_rb_s \neq 0$ because $\mathbb C$ has
no zero divisors (Ch. I §5). -/
theorem HasOrder.mul {f g : FPS C} {r s : ℕ} (hf : HasOrder f r) (hg : HasOrder g s) :
    HasOrder (f * g) (r + s) := by
  constructor
  · -- the coefficient of $T^{r+s}$ is $a_rb_s$: every other term has a factor $0$
    rw [coeff_mul, Finset.sum_eq_single r]
    · rw [Nat.add_sub_cancel_left]
      exact mul_ne_zero' hf.1 hg.1
    · intro k hk hkr
      rcases Nat.lt_or_gt_of_ne hkr with h | h
      · rw [hf.2 k h, zero_mul]
      · rw [hg.2 (r + s - k) (by have := Finset.mem_range.mp hk; omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · -- below $T^{r+s}$, each term $a_kb_{n-k}$ has $k < r$ or $n - k < s$
    intro n hn
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    by_cases h : k < r
    · rw [hf.2 k h, zero_mul]
    · rw [hg.2 (n - k) (by omega), mul_zero]

end OverC

/-! ## The geometric series

"A power series has order 0 if and only if it starts with a non-zero constant term. For
instance, the geometric series $1 + T + T^2 + \cdots$ has order 0." It is the formal
version of $1/(1 - T)$. -/

/-- **The geometric series** $1 + T + T^2 + T^3 + \cdots$ (p. 39): every coefficient is
$1$. -/
def geom : FPS R := ⟨fun _ => 1⟩

/-- **The geometric series inverts $1 - T$** (p. 40):
$(1 - T)(1 + T + T^2 + \cdots) = 1 + T + T^2 + \cdots - T - T^2 - \cdots = 1$. Multiplying
by $T$ moves the coefficients up one place, so all but the constant term cancel. -/
theorem one_sub_T_mul_geom : (1 - T) * geom = (1 : FPS R) := by
  ext n
  rw [sub_mul, one_mul, coeff_sub, T, coeff_single_mul, coeff_one]
  simp only [geom]
  split_ifs <;> first | (exfalso; omega) | simp

/-! ## Congruences mod $T^N$

Lang introduces these on p. 42, after the inverse; we need them already for the inverse,
where he says "it is then easy to verify". Two series are **congruent mod $T^N$** when
their terms of order $\leq N - 1$ coincide. Lean writes Lang's $f \equiv g \pmod{T^N}$ as
`f ≡ g [modT N]`. -/

/-- **Congruence mod $T^N$** (p. 42): $a_n = b_n$ for $n = 0, \dots, N - 1$. -/
def ModT (N : ℕ) (f g : FPS R) : Prop := ∀ n < N, f.coeff n = g.coeff n

@[inherit_doc] notation:50 f " ≡ " g " [modT " N "]" => ModT N f g

omit [CommRing R] in
theorem ModT.refl (N : ℕ) (f : FPS R) : f ≡ f [modT N] := fun _ _ => rfl

omit [CommRing R] in
theorem ModT.symm {N : ℕ} {f g : FPS R} (h : f ≡ g [modT N]) : g ≡ f [modT N] :=
  fun n hn => (h n hn).symm

omit [CommRing R] in
theorem ModT.trans {N : ℕ} {f g h : FPS R} (h₁ : f ≡ g [modT N]) (h₂ : g ≡ h [modT N]) :
    f ≡ h [modT N] := fun n hn => (h₁ n hn).trans (h₂ n hn)

instance (N : ℕ) : @Trans (FPS R) (FPS R) (FPS R) (ModT N) (ModT N) (ModT N) :=
  ⟨ModT.trans⟩

omit [CommRing R] in
/-- **Equality by congruences** (p. 43): $f = g$ if and only if $f \equiv g \pmod{T^N}$
for every $N$. -/
theorem eq_iff_modT {f g : FPS R} : f = g ↔ ∀ N, f ≡ g [modT N] := by
  constructor
  · rintro rfl N
    exact ModT.refl N f
  · intro h
    ext n
    exact h (n + 1) n (Nat.lt_succ_self n)

/-- **Congruences add** (p. 43). -/
theorem ModT.add {N : ℕ} {f₁ f₂ g₁ g₂ : FPS R} (hf : f₁ ≡ f₂ [modT N])
    (hg : g₁ ≡ g₂ [modT N]) : f₁ + g₁ ≡ f₂ + g₂ [modT N] := fun n hn => by
  rw [coeff_add, coeff_add, hf n hn, hg n hn]

/-- **Congruences multiply** (p. 43): the coefficient $d_n = \sum_{k \leq n} a_kb_{n-k}$
of a product only involves coefficients of order $\leq n$. -/
theorem ModT.mul {N : ℕ} {f₁ f₂ g₁ g₂ : FPS R} (hf : f₁ ≡ f₂ [modT N])
    (hg : g₁ ≡ g₂ [modT N]) : f₁ * g₁ ≡ f₂ * g₂ [modT N] := fun n hn => by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_range.mp hk
  rw [hf k (by omega), hg (n - k) (by omega)]

theorem ModT.sum {N : ℕ} {ι : Type*} (s : Finset ι) {t₁ t₂ : ι → FPS R}
    (h : ∀ i ∈ s, t₁ i ≡ t₂ i [modT N]) : ∑ i ∈ s, t₁ i ≡ ∑ i ∈ s, t₂ i [modT N] :=
  fun n hn => by
    rw [coeff_sum, coeff_sum]
    exact Finset.sum_congr rfl fun i hi => h i hi n hn

theorem ModT.pow {N : ℕ} {f g : FPS R} (h : f ≡ g [modT N]) (k : ℕ) :
    f ^ k ≡ g ^ k [modT N] := by
  induction k with
  | zero => exact ModT.refl N _
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- A series that vanishes below $T^a$ times one that vanishes below $T^b$ vanishes
below $T^{a+b}$: the lower bound behind $\operatorname{ord} fg = \operatorname{ord} f +
\operatorname{ord} g$, which also holds when $fg$ might be $0$. -/
theorem ModT.zero_mul_zero {a b : ℕ} {f g : FPS R} (hf : f ≡ 0 [modT a])
    (hg : g ≡ 0 [modT b]) : f * g ≡ 0 [modT a + b] := fun n hn => by
  rw [coeff_mul, coeff_zero]
  apply Finset.sum_eq_zero
  intro k hk
  have := Finset.mem_range.mp hk
  by_cases h : k < a
  · rw [hf k h, coeff_zero, zero_mul]
  · rw [hg (n - k) (by omega), coeff_zero, mul_zero]

/-- **The order of $h^k$ is at least $k$** (p. 40), when $h$ has constant term $0$:
$h^k$ is $c^kT^k + \text{higher terms}$. -/
theorem pow_modT_zero {h : FPS R} (h0 : h.coeff 0 = 0) (k : ℕ) : h ^ k ≡ 0 [modT k] := by
  induction k with
  | zero => exact fun n hn => absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    rw [pow_succ]
    exact ih.zero_mul_zero fun n hn => by rw [show n = 0 by omega, h0, coeff_zero]

/-- Terms that vanish below their index can be cut off: if $t_k \equiv 0 \pmod{T^k}$ for
every $k$, then the $n$-th coefficient of $t_0 + t_1 + \cdots + t_{m-1}$ is already that
of $t_0 + \cdots + t_n$, for any $m > n$. This is Lang's "if $m > n$, then $a_mh^m$ has
order $> n$". -/
theorem coeff_sum_range_eq {t : ℕ → FPS R} (ht : ∀ k, t k ≡ 0 [modT k]) {n m : ℕ}
    (hm : n < m) : (∑ k ∈ range m, t k).coeff n = (∑ k ∈ range (n + 1), t k).coeff n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_add, coeff_add, add_eq_left, coeff_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [ht _ n (by omega), coeff_zero]

/-! ## Inverses

"We say that $g$ is an inverse for $f$ if $fg = 1$." Since $1$ has order $0$, the
orders of $f$ and $g$ add up to $0$, so both are $0$: an invertible series starts with a
nonzero constant term. The converse is the main result of the section. -/

section OverC

open Nancago.Lang.ComplexAnalysis.Ch01 LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-- **An invertible series has order 0** (p. 40): if $fg = 1$, then
$\operatorname{ord} f = \operatorname{ord} g = 0$. -/
theorem hasOrder_zero_of_mul_eq_one {f g : FPS C} (hfg : f * g = 1) :
    HasOrder f 0 ∧ HasOrder g 0 := by
  have h1 : HasOrder (1 : FPS C) 0 := ⟨one_ne_zero', fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  have hne : ∀ u v : FPS C, u * v = 1 → u ≠ 0 := by
    rintro u v huv rfl
    exact h1.1 (by rw [← huv, zero_mul, coeff_zero])
  obtain ⟨r, hr⟩ := exists_hasOrder (hne f g hfg)
  obtain ⟨s, hs⟩ := exists_hasOrder (hne g f (by rw [mul_comm, hfg]))
  have := (hr.mul hs).unique (hfg ▸ h1)
  obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
  exact ⟨hr, hs⟩

end OverC

/-- **The inverse of $1 - h$** (p. 40): $\varphi = 1 + h + h^2 + h^3 + \cdots$, for $h$
with constant term $0$. Its $n$-th coefficient is that of the finite sum
$1 + h + \cdots + h^n$, since the later powers $h^m$, $m > n$, have order $> n$. -/
noncomputable def geomOf (h : FPS R) : FPS R := ⟨fun n => (∑ k ∈ range (n + 1), h ^ k).coeff n⟩

/-- $\varphi \equiv 1 + h + \cdots + h^{N-1} \pmod{T^N}$. -/
theorem geomOf_modT {h : FPS R} (h0 : h.coeff 0 = 0) (N : ℕ) :
    geomOf h ≡ ∑ k ∈ range N, h ^ k [modT N] := fun _ hn =>
  (coeff_sum_range_eq (pow_modT_zero h0) hn).symm

/-- **$(1 - h)\varphi = 1$** (p. 41). Mod $T^N$, $\varphi$ is the finite sum
$1 + h + \cdots + h^{N-1}$, and $(1 - h)(1 + h + \cdots + h^{N-1}) = 1 - h^N$ (Lang's
computation for the geometric series), which is $\equiv 1$ because $h^N$ has order
$\geq N$. So $(1 - h)\varphi$ is "1 + a power series of arbitrarily high order, and
consequently is equal to 1". -/
theorem one_sub_mul_geomOf {h : FPS R} (h0 : h.coeff 0 = 0) : (1 - h) * geomOf h = 1 := by
  rw [eq_iff_modT]
  intro N
  calc (1 - h) * geomOf h
      ≡ (1 - h) * ∑ k ∈ range N, h ^ k [modT N] := (ModT.refl N _).mul (geomOf_modT h0 N)
    _ = 1 - h ^ N := mul_neg_geom_sum h N
    _ ≡ 1 [modT N] := fun n hn => by
        rw [coeff_sub, pow_modT_zero h0 N n hn, coeff_zero, sub_zero]

section OverC

open Nancago.Lang.ComplexAnalysis.Ch01 LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-- **Every series with a nonzero constant term has an inverse** (p. 40). Lang's proof:
dividing by $a_0$ reduces to constant term $1$, so $f/a_0 = 1 - h$ with $h$ of constant
term $0$, and $1 - h$ has the inverse $\varphi = 1 + h + h^2 + \cdots$. Then
$f \cdot \varphi/a_0 = 1$. -/
theorem exists_inverse {f : FPS C} (hf : f.coeff 0 ≠ 0) : ∃ g, f * g = 1 := by
  -- $h = 1 - f/a_0$ has constant term $1 - a_0/a_0 = 0$
  have h0 : (1 - inv (f.coeff 0) • f).coeff 0 = 0 := by
    rw [coeff_sub, coeff_one, coeff_smul, inv_mul hf]
    simp only [↓reduceIte, sub_self]
  have key := one_sub_mul_geomOf h0
  set φ := geomOf (1 - inv (f.coeff 0) • f)
  -- `key` says $(f/a_0)\varphi = 1$
  rw [sub_sub_cancel, smul_eq_single_mul] at key
  refine ⟨single 0 (inv (f.coeff 0)) * φ, ?_⟩
  linear_combination key

/-- The geometric series has order $0$ (p. 39). -/
example : HasOrder (geom : FPS C) 0 :=
  ⟨one_ne_zero', fun n hn => absurd hn (Nat.not_lt_zero n)⟩

end OverC

/-! ### Computing an inverse

An inverse is unique, and so is its beginning: if $fP \equiv 1 \pmod{T^N}$, then $P$
agrees with the inverse of $f$ up to $T^{N-1}$. So to find the first coefficients of
$1/f$ it is enough to guess them and multiply out, which is how we check Lang's
example. -/

/-- **The beginning of an inverse** is determined mod $T^N$: if $fg = 1$ and
$fP \equiv 1$, then $g = g \cdot 1 \equiv g f P = P$. -/
theorem ModT.inverse {N : ℕ} {f g P : FPS R} (hfg : f * g = 1)
    (hP : f * P ≡ 1 [modT N]) : g ≡ P [modT N] :=
  calc g = g * 1 := (mul_one g).symm
    _ ≡ g * (f * P) [modT N] := (ModT.refl N g).mul hP.symm
    _ = P := by rw [← mul_assoc, mul_comm g f, hfg, one_mul]

section OverC

open Nancago.Lang.ComplexAnalysis.Ch01 LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-- A series with real coefficients $a_n$, viewed as a series over $\mathbb C$. -/
def ofReal (a : ℕ → ℝ) : FPS C := ⟨fun n => (a n : C)⟩

omit [LangComplex C] in
/-- The product of two series with real coefficients has real coefficients, computed in
$\mathbb R$ (condition 1 of Lang's definition of $\mathbb C$: the map
$\mathbb R \to \mathbb C$ respects sums and products). -/
theorem ofReal_mul (a b : ℕ → ℝ) :
    (ofReal a * ofReal b : FPS C) =
      ofReal fun n => ∑ k ∈ range (n + 1), a k * b (n - k) := by
  ext n
  simp only [coeff_mul, ofReal]
  push_cast
  rfl

/-- The formal **cosine** $\cos T = 1 - T^2/2! + T^4/4! - \cdots$ (p. 41): the
coefficients of the Taylor expansion of the cosine. -/
noncomputable def cosT : FPS C :=
  ofReal fun n => if Even n then (-1) ^ (n / 2) / n.factorial else 0

omit [LangComplex C] in
/-- **Example: $1/\cos T$** (p. 41). Up to $T^4$, the inverse of $\cos T$ is
$1 + \tfrac12 T^2 + \tfrac{5}{24}T^4$. Lang gets it from the geometric series:
$1/\cos T = 1 + h + h^2 + \cdots$ with $h = T^2/2! - T^4/4! + \cdots$, and up to order 4
this is $1 + \tfrac12 T^2 + (-\tfrac{1}{24} + \tfrac14)T^4$. We check the answer by
multiplying out (`ModT.inverse`); the coefficients are listed in order, from $T^0$. -/
theorem inv_cosT {g : FPS C} (hg : cosT * g = 1) :
    g ≡ ofReal (fun n => [1, 0, 1 / 2, 0, 5 / 24].getD n 0) [modT 5] := by
  refine ModT.inverse hg fun n hn => ?_
  rw [cosT, ofReal_mul, coeff_one]
  simp only [ofReal]
  interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.factorial]

end OverC

/-! ## Composition

"The substitution of $h$ in the geometric series used to find an inverse can be
generalized." If $h$ has constant term $0$, then $f(h) = a_0 + a_1h + a_2h^2 + \cdots$
makes sense: $h^m$ has order $\geq m$, so only finitely many terms contribute to each
coefficient. Like `geomOf`, the definition takes the $n$-th coefficient from the finite
sum up to $a_nh^n$. It is a total function, but only meaningful when $h$ has constant term
$0$, and every result about it assumes that. -/

/-- **Composition** $f \circ h = f(h)$ (p. 42), for $h$ with constant term $0$: the $n$-th
coefficient is that of $a_0 + a_1h + \cdots + a_nh^n$. -/
noncomputable def comp (f h : FPS R) : FPS R :=
  ⟨fun n => (∑ k ∈ range (n + 1), f.coeff k • h ^ k).coeff n⟩

/-- A multiple $af$ vanishes below $T^N$ when $f$ does. -/
theorem ModT.smul_zero {N : ℕ} {f : FPS R} (h : f ≡ 0 [modT N]) (a : R) :
    a • f ≡ 0 [modT N] := fun n hn => by rw [coeff_smul, h n hn, coeff_zero, mul_zero]

/-- $f(h) \equiv a_0 + a_1h + \cdots + a_{N-1}h^{N-1} \pmod{T^N}$. -/
theorem comp_modT_sum {h : FPS R} (h0 : h.coeff 0 = 0) (f : FPS R) (N : ℕ) :
    f.comp h ≡ ∑ k ∈ range N, f.coeff k • h ^ k [modT N] := fun _ hn =>
  (coeff_sum_range_eq (fun k => (pow_modT_zero h0 k).smul_zero (f.coeff k)) hn).symm

/-- The inverse $1 + h + h^2 + \cdots$ of $1 - h$ is the geometric series with $h$
substituted for $T$. -/
theorem geomOf_eq_comp (h : FPS R) : geomOf h = geom.comp h := by
  ext n
  simp only [geomOf, comp, geom, coeff_sum, coeff_smul, one_mul]

/-- The constant term of $f(h)$ is $a_0$. -/
theorem comp_coeff_zero (f h : FPS R) :
    (f.comp h).coeff 0 = f.coeff 0 := by
  simp [comp, coeff_smul, coeff_one]

/-! ## Polynomials

"This composition of power series, like addition and multiplication, can therefore be
computed by working only with polynomials." Lang's polynomials are ordinary polynomials
with complex coefficients, whose algebra he takes as known; we use Mathlib's, `R[X]`. A
polynomial is also a power series with finitely many nonzero coefficients (`ofPoly`),
and $P(h)$ is the finite sum $\sum c_k h^k$ (`evalPoly`): substituting into a polynomial
is "high-school algebra". -/

/-- A polynomial as a power series: the same coefficients. -/
noncomputable def ofPoly (P : R[X]) : FPS R := ⟨fun n => P.coeff n⟩

theorem ofPoly_mul (P Q : R[X]) : ofPoly (P * Q) = ofPoly P * ofPoly Q := by
  ext n
  simp only [ofPoly, Polynomial.coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Polynomials, as series, add and multiply as polynomials do: `ofPoly` is a ring
homomorphism. -/
noncomputable def ofPolyHom : R[X] →+* FPS R where
  toFun := ofPoly
  map_one' := by ext n; simp only [ofPoly, Polynomial.coeff_one, coeff_one]
  map_mul' := ofPoly_mul
  map_zero' := by ext n; simp only [ofPoly, Polynomial.coeff_zero, coeff_zero]
  map_add' P Q := by ext n; simp only [ofPoly, Polynomial.coeff_add, coeff_add]

/-- The numbers, as constant series. -/
def constHom : R →+* FPS R where
  toFun a := single 0 a
  map_one' := rfl
  map_mul' a b := by rw [single_mul_single]
  map_zero' := by ext n; simp only [coeff_single, coeff_zero, ite_self]
  map_add' a b := by
    ext n
    simp only [coeff_single, coeff_add]
    split_ifs <;> simp

/-- The value $P(h) = c_0 + c_1h + \cdots + c_mh^m$ of a polynomial $P$ at a series $h$. -/
noncomputable def evalPoly (P : R[X]) (h : FPS R) : FPS R := P.eval₂ constHom h

/-- **The truncation** of $f$ at $T^N$ (p. 42): the polynomial
$P = a_0 + a_1T + \cdots + a_{N-1}T^{N-1}$. Mathlib calls it `PowerSeries.trunc`. -/
noncomputable def trunc (N : ℕ) (f : FPS R) : R[X] := PowerSeries.trunc N (toPS f)

theorem coeff_trunc (N : ℕ) (f : FPS R) (n : ℕ) :
    (trunc N f).coeff n = if n < N then f.coeff n else 0 := by
  rw [trunc, PowerSeries.coeff_trunc, coeff_toPS]

/-- **Every series is congruent to a polynomial** of degree $\leq N - 1$ (p. 42),
namely its truncation $a_0 + a_1T + \cdots + a_{N-1}T^{N-1}$. -/
theorem modT_trunc (f : FPS R) (N : ℕ) : f ≡ ofPoly (trunc N f) [modT N] := fun n hn => by
  simp only [ofPoly, coeff_trunc, hn, ↓reduceIte]

/-- **The polynomial is unique** (p. 42): a polynomial of degree $\leq N - 1$ congruent
to $f$ mod $T^N$ is the truncation of $f$. -/
theorem trunc_unique {f : FPS R} {N : ℕ} {P : R[X]} (hP : P.degree < N)
    (hf : ofPoly P ≡ f [modT N]) : P = trunc N f := by
  ext n
  rw [coeff_trunc]
  split_ifs with hn
  · exact hf n hn
  · exact Polynomial.coeff_eq_zero_of_degree_lt (hP.trans_le (by exact_mod_cast not_lt.mp hn))

/-- Congruent series have the same truncation. -/
theorem trunc_congr {f₁ f₂ : FPS R} {N : ℕ} (h : f₁ ≡ f₂ [modT N]) :
    trunc N f₁ = trunc N f₂ := by
  ext n
  simp only [coeff_trunc]
  split_ifs with hn
  · exact h n hn
  · rfl

/-- **Substituting into a polynomial**: for a polynomial $P$, the composition $P \circ h$
of power series is the finite sum $P(h)$. -/
theorem ofPoly_comp (P : R[X]) {h : FPS R} (h0 : h.coeff 0 = 0) :
    (ofPoly P).comp h = evalPoly P h := by
  ext n
  have hM : P.natDegree < P.natDegree + n + 1 := by omega
  rw [comp_modT_sum h0 _ (P.natDegree + n + 1) n (by omega), evalPoly,
    Polynomial.eval₂_eq_sum_range' _ hM]
  simp only [ofPoly, smul_eq_single_mul]
  rfl

/-- Substituting congruent series into a polynomial gives congruent results:
$P(h_1) = c_0 + c_1h_1 + \cdots \equiv c_0 + c_1h_2 + \cdots = P(h_2)$. -/
theorem evalPoly_modT (P : R[X]) {N : ℕ} {h₁ h₂ : FPS R} (h : h₁ ≡ h₂ [modT N]) :
    evalPoly P h₁ ≡ evalPoly P h₂ [modT N] := by
  rw [evalPoly, evalPoly, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  exact ModT.sum _ fun i _ => (ModT.refl N _).mul (h.pow i)

/-- **Composition with a series is composition with its truncation**:
$f(h) \equiv P(h) \pmod{T^N}$ when $f \equiv P$. Both are
$a_0 + a_1h + \cdots + a_{N-1}h^{N-1}$ mod $T^N$. -/
theorem comp_modT_trunc {h : FPS R} (h0 : h.coeff 0 = 0) (f : FPS R) (N : ℕ) :
    f.comp h ≡ evalPoly (trunc N f) h [modT N] := by
  rw [← ofPoly_comp _ h0]
  refine (comp_modT_sum h0 f N).trans (ModT.symm ?_)
  refine (comp_modT_sum h0 _ N).trans (fun n hn => ?_)
  rw [Finset.sum_congr rfl fun k hk => by
    rw [show (ofPoly (trunc N f)).coeff k = f.coeff k from
      (modT_trunc f N k (Finset.mem_range.mp hk)).symm]]

/-! ## Congruences and composition

Lang's rules (p. 43): congruences can be added, multiplied (proved above, `ModT.add` and
`ModT.mul`; "we leave the sum and product to the reader"), and substituted into each
other. The last is his proof. -/

/-- **Congruences compose** (p. 43): if $f_1 \equiv f_2$ and $h_1 \equiv h_2
\pmod{T^N}$, with $h_1, h_2$ of constant term $0$, then $f_1(h_1) \equiv f_2(h_2)$.
Lang's proof: $f_1$ and $f_2$ have the same truncation $P$, so
$f_1(h_1) \equiv P(h_1) \equiv P(h_2) \equiv f_2(h_2)$. -/
theorem ModT.comp {N : ℕ} {f₁ f₂ h₁ h₂ : FPS R} (h₁0 : h₁.coeff 0 = 0)
    (h₂0 : h₂.coeff 0 = 0) (hf : f₁ ≡ f₂ [modT N]) (hh : h₁ ≡ h₂ [modT N]) :
    f₁.comp h₁ ≡ f₂.comp h₂ [modT N] :=
  calc f₁.comp h₁
      ≡ evalPoly (trunc N f₁) h₁ [modT N] := comp_modT_trunc h₁0 f₁ N
    _ ≡ evalPoly (trunc N f₁) h₂ [modT N] := evalPoly_modT _ hh
    _ = evalPoly (trunc N f₂) h₂ := by rw [trunc_congr hf]
    _ ≡ f₂.comp h₂ [modT N] := (comp_modT_trunc h₂0 f₂ N).symm

/-! ## The rules for composition

"If $f_1, f_2$ are power series, then $(f_1 + f_2)(h) = f_1(h) + f_2(h)$,
$(f_1f_2)(h) = f_1(h)f_2(h)$, and $(f_1/f_2)(h) = f_1(h)/f_2(h)$ if
$\operatorname{ord} f_2 = 0$. If $g, h$ have constant terms equal to 0, then
$f(g(h)) = (f \circ g)(h)$." Lang's method: check the rule mod $T^N$ for every $N$, where
it is a statement about polynomials. -/

/-- **Composition respects sums** (p. 44). This one follows straight from the
definition: the coefficients of $f(h)$ depend linearly on those of $f$. -/
theorem add_comp (f₁ f₂ h : FPS R) : (f₁ + f₂).comp h = f₁.comp h + f₂.comp h := by
  ext n
  simp only [comp, coeff_add, coeff_sum, coeff_smul, add_mul, sum_add_distrib]

/-- **Composition respects products** (p. 44). Mod $T^N$, with $P_1, P_2$ the
truncations of $f_1, f_2$: $(f_1f_2)(h) \equiv (P_1P_2)(h) = P_1(h)P_2(h) \equiv
f_1(h)f_2(h)$, where the middle step is the algebra of polynomials. -/
theorem mul_comp {h : FPS R} (h0 : h.coeff 0 = 0) (f₁ f₂ : FPS R) :
    (f₁ * f₂).comp h = f₁.comp h * f₂.comp h := by
  rw [eq_iff_modT]
  intro N
  calc (f₁ * f₂).comp h
      ≡ (ofPoly (trunc N f₁ * trunc N f₂)).comp h [modT N] := by
        refine ModT.comp h0 h0 ?_ (ModT.refl N h)
        rw [ofPoly_mul]
        exact (modT_trunc f₁ N).mul (modT_trunc f₂ N)
    _ = evalPoly (trunc N f₁) h * evalPoly (trunc N f₂) h := by
        rw [ofPoly_comp _ h0, evalPoly, Polynomial.eval₂_mul]
        rfl
    _ ≡ f₁.comp h * f₂.comp h [modT N] :=
        (comp_modT_trunc h0 f₁ N).symm.mul (comp_modT_trunc h0 f₂ N).symm

/-- $1(h) = 1$. -/
theorem one_comp {h : FPS R} (h0 : h.coeff 0 = 0) : (1 : FPS R).comp h = 1 := by
  have h1 : ofPoly (1 : R[X]) = 1 := by
    ext n
    simp only [ofPoly, Polynomial.coeff_one, coeff_one]
  rw [← h1, ofPoly_comp _ h0, evalPoly, Polynomial.eval₂_one, h1]

/-- **Composition respects quotients** (p. 44): if $f_2g = 1$, so that $f_1g$ is
$f_1/f_2$, then $(f_1g)(h) \cdot f_2(h) = f_1(h)$: that is,
$(f_1/f_2)(h) = f_1(h)/f_2(h)$. It follows from the product rule and $1(h) = 1$. -/
theorem div_comp {h : FPS R} (h0 : h.coeff 0 = 0) {f₂ g : FPS R} (hg : f₂ * g = 1)
    (f₁ : FPS R) : (f₁ * g).comp h * f₂.comp h = f₁.comp h := by
  rw [mul_comp h0, mul_assoc, ← mul_comp h0, mul_comm g, hg, one_comp h0, mul_one]

/-- Substituting a series into a polynomial truncation: $P(Q)$ as series is the
polynomial $P \circ Q$. -/
theorem evalPoly_ofPoly (P Q : R[X]) : evalPoly P (ofPoly Q) = ofPoly (P.comp Q) := by
  have hC : ofPolyHom.comp Polynomial.C = (constHom : R →+* FPS R) := by
    ext a n
    simp only [RingHom.comp_apply, ofPolyHom, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, ofPoly, Polynomial.coeff_C, constHom, coeff_single]
  change _ = ofPolyHom (P.eval₂ Polynomial.C Q)
  rw [Polynomial.hom_eval₂, hC]
  rfl

/-- **Composition is associative** (p. 44): $f(g(h)) = (f \circ g)(h)$ when $g, h$ have
constant term $0$. Lang's proof: with $P, Q$ the truncations of $f, g$ mod $T^N$,
$f(g(h)) \equiv P(Q(h)) = (P \circ Q)(h) \equiv (f \circ g)(h)$, where the middle
equality is "the ordinary theory of polynomials". (Lang also truncates $h$; there is no
need.) -/
theorem comp_assoc {g h : FPS R} (g0 : g.coeff 0 = 0) (h0 : h.coeff 0 = 0) (f : FPS R) :
    f.comp (g.comp h) = (f.comp g).comp h := by
  have gh0 : (g.comp h).coeff 0 = 0 := by rw [comp_coeff_zero, g0]
  rw [eq_iff_modT]
  intro N
  calc f.comp (g.comp h)
      ≡ evalPoly (trunc N f) (g.comp h) [modT N] := comp_modT_trunc gh0 f N
    _ ≡ evalPoly (trunc N f) (evalPoly (trunc N g) h) [modT N] :=
        evalPoly_modT _ (comp_modT_trunc h0 g N)
    _ = evalPoly ((trunc N f).comp (trunc N g)) h := (Polynomial.eval₂_comp constHom).symm
    _ = (ofPoly ((trunc N f).comp (trunc N g))).comp h := (ofPoly_comp _ h0).symm
    _ ≡ (f.comp g).comp h [modT N] := by
        refine ModT.comp h0 h0 ?_ (ModT.refl N h)
        rw [← evalPoly_ofPoly]
        exact (evalPoly_modT _ (modT_trunc g N).symm).trans (comp_modT_trunc g0 f N).symm

/-! ## Quotients

Lang ends the section with quotients $f/g$, $g \neq 0$, "just as fractions $m/n$ are
formed with integers", $f/g$ and $f_1/g_1$ being equal when $fg_1 = f_1g$. Factoring out
the lowest power of $T$ shows what they look like: power series with finitely many
negative powers of $T$ (Laurent series; Mathlib's `LaurentSeries`). We do not build
them as a new type; the two facts Lang states about them are below. -/

/-- **Factoring out the order** (p. 45): a series of order $m$ is
$f = T^m u$ with $u$ of nonzero constant term (Lang writes $u = a_m(1 + h(T))$).
Since $u$ is invertible, $1/f = T^{-m}\, u^{-1}$, which has finitely many negative powers
of $T$. -/
theorem eq_T_pow_mul {f : FPS R} {m : ℕ} (hf : HasOrder f m) :
    ∃ u : FPS R, u.coeff 0 ≠ 0 ∧ f = T ^ m * u := by
  refine ⟨⟨fun n => f.coeff (n + m)⟩, by simpa using hf.1, ?_⟩
  ext n
  rw [T_pow, coeff_single_mul]
  split_ifs with h
  · change f.coeff n = 1 * f.coeff (n - m + m)
    rw [one_mul, Nat.sub_add_cancel h]
  · exact hf.2 n (by omega)

section OverC

open Nancago.Lang.ComplexAnalysis.Ch01 LangComplex

variable {C : Type*} [CommRing C] [Algebra ℝ C] [LangComplex C]

/-- **The order of a quotient** (p. 45). Lang defines $\operatorname{ord}(f/g)$ through
the expansion with negative powers; it comes to $\operatorname{ord} f -
\operatorname{ord} g$. This depends only on the quotient: if $f/g = f_1/g_1$, that is
$fg_1 = f_1g$, then $\operatorname{ord} f - \operatorname{ord} g =
\operatorname{ord} f_1 - \operatorname{ord} g_1$, by the order of a product. The same
rule gives Lang's $\operatorname{ord} \varphi\varphi_1 = \operatorname{ord} \varphi +
\operatorname{ord} \varphi_1$ for quotients. -/
theorem quotient_order {f g f₁ g₁ : FPS C} {r s r₁ s₁ : ℕ} (hf : HasOrder f r)
    (hg : HasOrder g s) (hf₁ : HasOrder f₁ r₁) (hg₁ : HasOrder g₁ s₁)
    (h : f * g₁ = f₁ * g) : (r : ℤ) - s = r₁ - s₁ := by
  have := (hf.mul hg₁).unique (h ▸ hf₁.mul hg)
  omega

/-- The formal **sine** $\sin T = T - T^3/3! + T^5/5! - \cdots$. -/
noncomputable def sinT : FPS C :=
  ofReal fun n => if Odd n then (-1) ^ (n / 2) / n.factorial else 0

/-- $\sin T / T = 1 - T^2/3! + T^4/5! - \cdots$. -/
noncomputable def sinT_div_T : FPS C :=
  ofReal fun n => if Even n then (-1) ^ (n / 2) / (n + 1).factorial else 0

omit [LangComplex C] in
/-- $\sin T = T\,(1 - T^2/3! + T^4/5! - \cdots)$. -/
theorem sinT_eq : (sinT : FPS C) = T * sinT_div_T := by
  ext n
  rw [T, coeff_single_mul]
  cases n with
  | zero => simp [sinT, ofReal]
  | succ k =>
    simp only [sinT, sinT_div_T, ofReal, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
      one_mul, Nat.odd_add_one, Nat.not_odd_iff_even]
    split_ifs with hk
    · obtain ⟨j, rfl⟩ := hk
      rw [show (j + j + 1) / 2 = (j + j) / 2 by omega]
    · rfl

omit [LangComplex C] in
/-- **Example: $1/\sin T$** (p. 45). Since $\sin T = T\,(1 - T^2/3! + T^4/5! - \cdots)$,
$1/\sin T$ is $1/T$ times the inverse $g$ of the second factor, and
$g = 1 + \tfrac16T^2 + \tfrac{7}{360}T^4 + \cdots$. So
$$\frac{1}{\sin T} = \frac1T + \frac{1}{3!}T + \Bigl(\frac{1}{(3!)^2} - \frac{1}{5!}\Bigr)T^3
+ \cdots = \frac1T + \frac16T + \frac{7}{360}T^3 + \cdots.$$ -/
theorem inv_sinT_div_T {g : FPS C} (hg : sinT_div_T * g = 1) :
    g ≡ ofReal (fun n => [1, 0, 1 / 6, 0, 7 / 360].getD n 0) [modT 5] := by
  refine ModT.inverse hg fun n hn => ?_
  rw [sinT_div_T, ofReal_mul, coeff_one]
  simp only [ofReal]
  interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.factorial]

end OverC

end FPS

/-! ## Mathlib's view

Mathlib's formal power series are `PowerSeries R`, written `R⟦X⟧`, with coefficients
`PowerSeries.coeff n f`. Its product is ours (`PowerSeries.coeff_mul`, summed over pairs
$(i, j)$ with $i + j = n$), which is how the appendix borrows the laws of arithmetic.
Mathlib's order takes values in $\mathbb N \cup \{\infty\}$, with $\infty$ the order of
$0$, so it is a function rather than a relation. Inverses are `PowerSeries.invOfUnit`;
composition is `PowerSeries.subst`, defined for any `a` with
`PowerSeries.HasSubst a` (for instance constant term $0`:
`PowerSeries.HasSubst.of_constantCoeff_zero`), with `PowerSeries.subst_mul` and
`PowerSeries.subst_comp_subst_apply` for Lang's rules. Quotients are `LaurentSeries`. -/

open PowerSeries in
example (φ ψ : PowerSeries ℂ) : (φ * ψ).order = φ.order + ψ.order := order_mul φ ψ

open PowerSeries in
example (φ : PowerSeries ℂ) : IsUnit φ ↔ IsUnit (constantCoeff φ) :=
  isUnit_iff_constantCoeff

end Nancago.Lang.ComplexAnalysis.Ch02

end
