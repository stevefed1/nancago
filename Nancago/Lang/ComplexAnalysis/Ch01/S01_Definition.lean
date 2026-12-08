import Mathlib

/-!
# Lang, *Complex Analysis*, Chapter I, §1: Definition

Lang opens by defining `ℂ` as `ℝ²` with the multiplication
`(a, b)(a', b') = (aa' - bb', ab' + a'b)`, then develops the
absolute value `|z| = √(z z̄)` and its basic properties.

## How this file is organised

Every file in `Nancago/Lang` follows the same three-part pattern:

1. **Lang's statement**: quoted or paraphrased, with page reference.
2. **Mathlib's version**: the name Mathlib uses (so you can `#check` it and
   jump to the source), plus any notational gap between Lang and Mathlib.
3. **A proof for humans**: either our own proof, written to mirror Lang's
   argument step by step, or an explanation of how Mathlib's proof works.

## Notation bridge (Lang → Mathlib)

| Lang         | Mathlib            | Notes                                         |
|--------------|--------------------|-----------------------------------------------|
| `|z|`        | `‖z‖`              | Mathlib uses the general *norm* on ℂ.         |
| `z̄`          | `conj z` / `starRingEnd ℂ z` | needs `open ComplexConjugate`.     |
| `Re z`       | `z.re`             |                                               |
| `i`          | `Complex.I`        |                                               |
-/

namespace Nancago.Lang.ComplexAnalysis.Ch01

open Complex ComplexConjugate

/-! ## `ℂ` really is `ℝ²` with Lang's multiplication -/

/-- Lang's definition of multiplication, componentwise. In Mathlib this holds
construction: `simp` unfolds `Complex.mul_re`/`mul_im`, then `ring` finishes. -/
theorem mul_def (a b a' b' : ℝ) :
    (⟨a, b⟩ : ℂ) * ⟨a', b'⟩ = ⟨a * a' - b * b', a * b' + a' * b⟩ := by
  apply Complex.ext
  all_goals simp
  ring

/-- `i² = -1`. -/
example : I ^ 2 = -1 := I_sq

/-! ## The absolute value -/

/-- **Lang, p. 3**: `|zw| = |z||w|`.  Mathlib: `Complex.norm_mul`. -/
example (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ := Complex.norm_mul z w

/-- **Lang, p. 3**: `z z̄ = |z|²`.  Mathlib: `Complex.mul_conj`, which states it
with the coercion `((normSq z : ℝ) : ℂ)`. -/
example (z : ℂ) : z * conj z = (‖z‖ ^ 2 : ℝ) := by
  rw [mul_conj, normSq_eq_norm_sq]

/-- **Lang, p. 4**, the key identity behind the triangle inequality:
`|z + w|² = |z|² + 2 Re(z w̄) + |w|²`.

*Proof idea (Lang):* expand `(z + w)(z̄ + w̄)` and note
`z w̄ + z̄ w = z w̄ + conj(z w̄) = 2 Re(z w̄)`.

*In Lean:* `normSq` is the polynomial `re² + im²`, so after splitting every
complex number into real and imaginary parts the identity is a polynomial
identity over `ℝ`, which `ring` proves. -/
theorem normSq_add' (z w : ℂ) :
    normSq (z + w) = normSq z + 2 * (z * conj w).re + normSq w := by
  simp only [normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
  ring

/-- **Lang, p. 4**: `Re z ≤ |z|`. -/
theorem re_le_norm' (z : ℂ) : z.re ≤ ‖z‖ := Complex.re_le_norm z

/-- **Lang, p. 4**: the triangle inequality `|z + w| ≤ |z| + |w|`,
proved the way Lang does it rather than by appeal to `norm_add_le`.

1. By `normSq_add'`, `|z + w|² = |z|² + 2 Re(z w̄) + |w|²`.
2. `Re(z w̄) ≤ |z w̄| = |z||w|`.
3. Hence `|z + w|² ≤ (|z| + |w|)²`; take square roots (both sides `≥ 0`). -/
theorem triangle (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := by
  have step2 : (z * conj w).re ≤ ‖z‖ * ‖w‖ := by
    calc (z * conj w).re ≤ ‖z * conj w‖ := re_le_norm' _
      _ = ‖z‖ * ‖w‖ := by rw [Complex.norm_mul, Complex.norm_conj]
  have step3 : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_add', normSq_eq_norm_sq, normSq_eq_norm_sq]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp step3

/-! ## A preview of where we are heading

Lang proves the following in Chapter III (via Cauchy's formula). We record the
Mathlib names here so the reader can see them already working. -/

/-- **Liouville's theorem** (Lang, Ch. III, §7). -/
example (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hb : Bornology.IsBounded (Set.range f)) :
    ∃ c, ∀ z, f z = c :=
  hf.exists_const_forall_eq_of_bounded hb

/-- **Fundamental Theorem of Algebra** (Lang, Ch. III, §7), proved in Mathlib
from Liouville exactly as Lang does: if `p` had no root, `1/p` would be
entire and bounded, hence constant. -/
example (p : Polynomial ℂ) (hp : 0 < p.degree) : ∃ z, p.IsRoot z :=
  Complex.exists_root hp

end Nancago.Lang.ComplexAnalysis.Ch01
