<!-- Generated from Nancago/Primer.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# A Lean primer for mathematicians who know Haskell

This chapter is a *literate* Lean file. The prose you are reading lives in comments
inside `Nancago/Primer.lean`, and every code block was checked by Lean when the book
was built. Nothing here is pseudocode. (The one excerpt quoted from Mathlib, in §10, is
verbatim and checked by Mathlib's own build.)

It assumes you know a typed functional language (Haskell) and some undergraduate
mathematics, and it aims to answer one question: **what does mathematics look like
when it is a program?**

1. Propositions are types, proofs are programs
2. Dependent types: quantifiers as functions and pairs
3. Tactics: writing proofs interactively
4. Typeclasses and the algebraic hierarchy
5. Coercions: $`\mathbb N \subset \mathbb Z \subset \mathbb Q \subset \mathbb R \subset \mathbb C`$
6. Total functions and junk values
7. Sets, subtypes and structures
8. Filters: how Mathlib says "limit"
9. Classical logic, `noncomputable`, and axioms
10. Reading real Mathlib: the Fundamental Theorem of Algebra
11. Finding your way around Mathlib
12. What "all of mathematics" looks like as a codebase

```lean
import Mathlib
```

```lean
namespace Nancago.Primer

open Filter Topology Polynomial
```

## 1. Propositions are types, proofs are programs

In Haskell, `const :: a -> b -> a` is a program. Under the Curry–Howard
correspondence, the *type* `a -> b -> a` can be read as the proposition
"$`A`$ implies ($`B`$ implies $`A`$)", and `const` as its proof.

Haskell only lets you squint at this. Lean builds it in. There is a type `Prop` of
propositions; each `p : Prop` is itself a type, and a *proof* of `p` is a term `h : p`.
A `theorem` is a definition whose type happens to be a proposition.

"$`A \Rightarrow (B \Rightarrow A)`$", proved by Haskell's `const`.

```lean
theorem const_proof (A B : Prop) : A → B → A := fun a _ => a
```

The logical connectives are ordinary data types. `∧` is a pair, `∨` is `Either`,
`False` is the empty type `Void`, and `¬A` is *defined* as `A → False`. A proof by
cases is pattern matching:

```lean
example (A B : Prop) : A ∧ B → B ∧ A := fun ⟨a, b⟩ => ⟨b, a⟩

example (A B : Prop) : A ∨ B → B ∨ A
  | .inl a => .inr a
  | .inr b => .inl b

example (A : Prop) : A → ¬¬A := fun a notA => notA a
```

One crucial difference from data: **proofs are irrelevant**. Any two proofs of the same
proposition are equal, and Lean knows it definitionally. The kernel cares *that* a
proof exists, never *which* one. (This project cares which one, because our second goal
is explanation.)

```lean
example (p : Prop) (h₁ h₂ : p) : h₁ = h₂ := rfl
```

## 2. Dependent types: quantifiers as functions and pairs

Haskell's types can mention other types; Lean's types can mention *values*. That
one extra freedom is what lets types express mathematics.

* A proof of $`\forall n, P(n)`$ is a **function** that takes `n` and returns a proof of
  `P n`. The *type* of the output depends on the *value* of the input. This is a
  dependent function type, written `(n : ℕ) → P n` or `∀ n, P n`.
* A proof of $`\exists x, P(x)`$ is a **pair**: a witness and a proof about it.
* Equality `a = b` is itself a type. `rfl` inhabits `a = a`, and Lean accepts `rfl` for
  `a = b` whenever `a` and `b` compute to the same thing.

```lean
theorem add_zero' : ∀ n : ℕ, n + 0 = n := fun _ => rfl

example : ∃ n : ℕ, n * n = 49 := ⟨7, rfl⟩
```

Induction is structural recursion: a proof of `P (n + 1)` may call the proof of `P n`.
Here is $`2 \sum_{i=0}^{n} i = n(n+1)`$, written as a recursive function:

```lean
theorem gauss : ∀ n : ℕ, 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1)
  | 0 => rfl
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, gauss k]  -- `gauss k` is the inductive hypothesis
    ring
```

## 3. Tactics: writing proofs interactively

Writing proof terms by hand gets impractical fast. After `by`, you write a **tactic
script** instead: a metaprogram that builds the term for you. In an editor
(VS Code with the Lean 4 extension, or <https://live.lean-lang.org>) you see the current
**goal state** after each line: the hypotheses you have, and the proposition still to
prove. Proving is a dialogue with that state.

The tactics you will meet most often:

| tactic | what it does |
|---|---|
| `intro x` | prove `∀ x, …` or `A → …` by introducing `x` |
| `exact t` | close the goal with the term `t` |
| `apply f` | reduce the goal to `f`'s hypotheses |
| `rw [h]` | rewrite with an equation `h : a = b` |
| `simp` | simplify with Mathlib's library of simplification lemmas |
| `ring`, `linarith`, `nlinarith`, `positivity` | decide algebra and inequality goals |
| `calc` | a chain of `=`/`≤`/`<` steps, as on paper |
| `have h : P := …` | an intermediate lemma: Lang's "First we show…" |
| `obtain ⟨x, hx⟩ := h` | unpack an `∃` or `∧` |
| `by_contra h` | proof by contradiction |
| `exact?`, `apply?` | **search** Mathlib for a lemma that closes the goal |

Here is a small proof written the way a textbook would write it:

If $`x^2 = 4`$ and $`x > 0`$ then $`x = 2`$.

```lean
example (x : ℝ) (hsq : x ^ 2 = 4) (hpos : 0 < x) : x = 2 := by
  have factored : (x - 2) * (x + 2) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp factored with h | h
  · linarith          -- case `x - 2 = 0`
  · linarith          -- case `x + 2 = 0` contradicts `x > 0`
```

## 4. Typeclasses and the algebraic hierarchy

Lean's typeclasses work like Haskell's, but Mathlib uses them to encode Bourbaki's
*structures*. There is a large hierarchy: `Monoid`, `Group`, `Ring`, `CommRing`,
`Field`, `TopologicalSpace`, `MetricSpace`, `NormedField`, `NormedSpace`,
`CompleteSpace`, … linked by `extends`. A theorem asks for exactly the structure it
needs, in square brackets, and then applies to every instance.

Stated once, for every commutative ring.

```lean
theorem diff_of_squares {R : Type*} [CommRing R] (a b : R) :
    a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring

example (z w : ℂ) : z ^ 2 - w ^ 2 = (z + w) * (z - w) := diff_of_squares z w
example (a b : ZMod 7) : a ^ 2 - b ^ 2 = (a + b) * (a - b) := diff_of_squares a b
example (A B : Polynomial ℚ) : A ^ 2 - B ^ 2 = (A + B) * (A - B) := diff_of_squares A B
```

This has a big consequence for reading Mathlib. **Theorems are stated in maximal
generality.** Liouville's theorem is not about `ℂ → ℂ`. It is about
`f : E → F` for any complex normed spaces `E` and `F` (with `F` complete). Lang's
version is the special case `E = F = ℂ`, which is why so many of our "bridge" files
start by specialising a Mathlib statement.

## 5. Coercions: $`\mathbb N \subset \mathbb Z \subset \mathbb Q \subset \mathbb R \subset \mathbb C`$

On paper, $`\mathbb N \subset \mathbb R`$. In Lean, `ℕ` and `ℝ` are different types, and
`(n : ℝ)` means "the image of `n` under the canonical map `ℕ → ℝ`". Lean inserts these
casts automatically and displays them as `↑n`. The tactics `push_cast`, `norm_cast` and
`exact_mod_cast` move casts around so you rarely have to think about them.

```lean
example (n : ℕ) (h : 3 ≤ n) : (3 : ℝ) ≤ n := by exact_mod_cast h

example (a b : ℕ) : ((a + b : ℕ) : ℂ) = (a : ℂ) + (b : ℂ) := by push_cast; rfl
```

## 6. Total functions and junk values

Every Lean function is total. So what is $`1/0`$? Mathlib's answer: **it is $`0`$**. Likewise
$`\sqrt{-1} = 0`$ in `ℝ`, and natural-number subtraction truncates: $`3 - 5 = 0`$.

```lean
example : (1 : ℝ) / 0 = 0 := div_zero 1
example : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
example : (3 : ℕ) - 5 = 0 := rfl
```

This is not a cheat. The hypothesis moves from the *definition* to the *theorems*: you
cannot cancel a division without proving the denominator is nonzero.

```lean
example (a b : ℝ) (hb : b ≠ 0) : a / b * b = a := div_mul_cancel₀ a hb
```

For complex analysis, the important junk values are `deriv f z`, which is `0` where
`f` is not differentiable, and integrals, which are `0` where the integrand is not
integrable. So a lemma about `deriv` almost always carries a differentiability
hypothesis. When you translate Lang, check that hypothesis is there.

```lean
example : deriv (fun x : ℝ => |x|) 0 = 0 := by
  apply deriv_zero_of_not_differentiableAt
  exact not_differentiableAt_abs_zero
```

## 7. Sets, subtypes and structures

A set of `α`s is just a predicate: `Set α` is defined as `α → Prop`, and membership in
`{x | P x}` *is* `P x`. A
*subtype* `{x : α // p x}` packages an element with a proof about it. That is how you get
"the type of points of the unit disc".

Structures are records. Lang defines $`\mathbb C`$ as $`\mathbb R^2`$ with a special
multiplication, and so does Mathlib: `ℂ` is the structure `Complex` with fields
`re : ℝ` and `im : ℝ`.

```lean
example (P : ℂ → Prop) (z : ℂ) : z ∈ {w | P w} ↔ P z := Iff.rfl

example (z : ℂ) : z ∈ Metric.ball (0 : ℂ) 1 ↔ ‖z‖ < 1 := by simp

example : (⟨3, 4⟩ : ℂ).re = 3 := rfl
```

Lang's basic vocabulary translates as follows.

| Lang | Mathlib |
|---|---|
| $`U`$ open | `IsOpen U` |
| $`U`$ connected | `IsConnected U` (or `IsPreconnected`) |
| $`f`$ holomorphic on $`U`$ | `DifferentiableOn ℂ f U` |
| $`f`$ analytic at $`z_0`$ | `AnalyticAt ℂ f z₀` |
| $`f`$ entire | `Differentiable ℂ f` |
| $`f'(z)`$ | `deriv f z` |

On an open set, holomorphic and analytic agree. This is a deep theorem (Lang's
Chapter II–III) that Mathlib proves via Cauchy's integral formula:

```lean
example (f : ℂ → ℂ) (U : Set ℂ) (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) :
    AnalyticOnNhd ℂ f U :=
  hf.analyticOnNhd hU
```

## 8. Filters: how Mathlib says "limit"

This is the idea that most surprises newcomers. Lang has many notions of limit:
$`\lim_{z\to a}`$, $`\lim_{n\to\infty}`$, $`\lim_{|z|\to\infty}`$, limits from the right,
limits along a set, and so on. Each needs its own $`\varepsilon`$–$`\delta`$ definition and
its own copy of every theorem. Mathlib replaces all of them with one notion.

A **filter** on $`X`$ is a collection of "large" subsets of $`X`$: closed under supersets and
finite intersections. Each kind of limit is a filter:

| filter | its large sets | meaning |
|---|---|---|
| `𝓝 a` | sets containing a neighbourhood of $`a`$ | "$`x`$ near $`a`$" |
| `atTop` (on `ℕ`) | sets containing some tail $`\{n \ge N\}`$ | "$`n \to \infty`$" |
| `cocompact ℂ` | complements of compact sets | "$`\lvert z\rvert \to \infty`$" |
| `𝓝[≠] a` | punctured neighbourhoods | "$`x \to a`$, $`x \ne a`$" |

Then **`Tendsto f l₁ l₂`** means: *the preimage of every $`l_2`$-large set is
$`l_1`$-large*. "$`f(x) \to b`$ as $`x \to a`$" is `Tendsto f (𝓝 a) (𝓝 b)`.
"$`|f(z)| \to \infty`$ as $`|z|\to\infty`$" is `Tendsto (‖f ·‖) (cocompact ℂ) atTop`. One
definition and one composition lemma (`Tendsto.comp`) cover every case.

Mathlib proves that the filter definition unfolds to the familiar one:

```lean
example (f : ℝ → ℝ) (a b : ℝ) :
    Tendsto f (𝓝 a) (𝓝 b) ↔ ∀ ε > 0, ∃ δ > 0, ∀ x, dist x a < δ → dist (f x) b < ε :=
  Metric.tendsto_nhds_nhds

example : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat
```

A companion notion: `∀ᶠ x in l, P x` ("eventually, for $`x`$ along $`l`$, $`P(x)`$") means
$`\{x \mid P(x)\}`$ is $`l`$-large. "For all $`z`$ sufficiently close to $`z_0`$" is
`∀ᶠ z in 𝓝 z₀, …`, and Lang uses that phrase constantly.

(For Haskell readers: `Filter` is a monad, and `Tendsto` is monotonicity of `map`.)

## 9. Classical logic, `noncomputable`, and axioms

Lean's core logic is constructive, but Mathlib freely uses the law of excluded middle
and the axiom of choice, as ordinary mathematics does. The price is that some
definitions cannot be executed. You cannot `#eval` a real number, so such definitions
are marked `noncomputable`. Since proofs are erased at runtime, this never affects
their validity.

Every theorem rests on exactly three axioms beyond Lean's type theory:
`propext` (equivalent propositions are equal), `Quot.sound` (quotients behave), and
`Classical.choice`. The command `#print axioms T` lists what `T` depends on. That is our
first audit check on any claimed proof: anything beyond those three (a `sorryAx`, or a
custom `axiom`) means the proof is incomplete or rests on assumptions.

## 10. Reading real Mathlib: the Fundamental Theorem of Algebra

Here is Mathlib's proof, verbatim from `Mathlib/Analysis/Complex/Polynomial/Basic.lean`:

```lean
theorem exists_root {f : ℂ[X]} (hf : 0 < degree f) : ∃ z : ℂ, IsRoot f z := by
  by_contra! hf'
  have (z : ℂ) : (f.eval z)⁻¹ = 0 :=
    (f.differentiable.inv hf').apply_eq_of_tendsto_cocompact z <|
      Metric.cobounded_eq_cocompact (α := ℂ) ▸ (Filter.tendsto_inv₀_cobounded.comp <| by
        simpa only [tendsto_norm_atTop_iff_cobounded]
          using f.tendsto_norm_atTop hf tendsto_norm_cobounded_atTop)
  obtain rfl : f = C 0 := Polynomial.funext fun z ↦ inv_injective <| by simp [this]
  simp at hf
```

It is dense, because Mathlib optimises for brevity and robustness, not for reading.
Here is the same argument unrolled into Lang's steps, one `have` per sentence of the
textbook proof:

**Fundamental Theorem of Algebra.** A non-constant complex polynomial has a root.

*Proof (Lang).* Suppose $`f`$ has no root. Then $`g = 1/f`$ is entire. Since
$`|f(z)| \to \infty`$ as $`|z| \to \infty`$, we get $`g(z) \to 0`$, so $`g`$ is bounded and by
Liouville's theorem constant, hence $`g \equiv 0`$. But $`g(z) = 1/f(z)`$ is never $`0`$.

```lean
theorem fta (f : ℂ[X]) (hf : 0 < f.degree) : ∃ z : ℂ, f.IsRoot z := by
  -- Suppose `f` has no root. (`by_contra!` also pushes the negation inside the `∃`.)
  by_contra! no_root
  -- Then `g = 1/f` is entire.
  have g_entire : Differentiable ℂ (fun z => (f.eval z)⁻¹) :=
    f.differentiable.inv no_root
  -- `|f(z)| → ∞` as `|z| → ∞` ("cobounded" = complements of bounded sets).
  have f_large : Tendsto (fun z => ‖f.eval z‖) (Bornology.cobounded ℂ) atTop :=
    f.tendsto_norm_atTop hf tendsto_norm_cobounded_atTop
  -- Hence `g(z) → 0` as `|z| → ∞`.
  have g_small : Tendsto (fun z => (f.eval z)⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp f_large)
  -- Liouville: an entire function with a limit at ∞ is constant, equal to that limit.
  have g_zero : ∀ z, (f.eval z)⁻¹ = 0 := fun z =>
    g_entire.apply_eq_of_tendsto_cocompact z g_small
  -- But `1/f(0) = 0` forces `f(0) = 0`, contradicting `no_root`.
  exact no_root 0 (by simpa using g_zero 0)
```

Some things to notice:

* `f.differentiable` is **dot notation**. Because `f : Polynomial ℂ`, Lean resolves it to
  `Polynomial.differentiable f`. Likewise `g_entire.apply_eq_of_tendsto_cocompact` is
  `Differentiable.apply_eq_of_tendsto_cocompact g_entire`. Lemma names are
  namespaced by the type of their main hypothesis.
* Mathlib's own proof ends differently: it shows `f = C 0` and contradicts `hf`. Ours goes
  straight back to `no_root`. Both are correct, and proof irrelevance means Lean doesn't
  care which we use. Choosing the clearer one is our job.
* The analytic content is all in two library lemmas: `Polynomial.tendsto_norm_atTop`
  (growth of polynomials) and Liouville. This is the "commonalities" theme: a big theorem
  that reduces to a few reusable facts.

## 11. Finding your way around Mathlib

* **Names are predictable.** A name spells out the statement: `mul_comm` is $`ab = ba`$,
  `Complex.norm_conj` is $`\lvert\bar z\rvert = \lvert z\rvert`$, and `lt_of_le_of_lt` is
  "$`a < c`$ from $`a \le b`$ and $`b < c`$". `_of_` separates the conclusion from the
  hypotheses, and `_iff` marks an equivalence (`mul_eq_zero : a * b = 0 ↔ a = 0 ∨ b = 0`). See the
  [naming conventions](https://leanprover-community.github.io/contribute/naming.html).
* **Search tactics:** `exact?` and `apply?` search the library for a lemma that fits the
  current goal; `simp?` reports which simp lemmas it used. Names change between Mathlib
  versions, so use these rather than memory.
* **Search engines:** [Loogle](https://loogle.lean-lang.org) searches by type pattern
  (`?a * ?b = ?b * ?a`); [LeanSearch](https://leansearch.net) searches by natural language.
* **API docs:** <https://leanprover-community.github.io/mathlib4_docs/> renders every
  docstring, with source links.
* **Commands:** `#check t` shows a type, `#print t` a definition, `#print axioms t` the
  axioms used.

## 12. What "all of mathematics" looks like as a codebase

Mathlib has roughly 8,700 files and a quarter of a million declarations, organised as one
large **import DAG**. Roughly: `Logic`, `Order` and `Data` at the bottom; then
`Algebra`, `Topology` and `MeasureTheory`; then `Analysis`, `NumberTheory`,
`AlgebraicGeometry` and so on on top. Each file introduces a few definitions and then
an **API**: dozens of small lemmas (many tagged `@[simp]`) that make the definition
pleasant to use. Most of Mathlib's bulk is this API, not the big theorems.

Mathlib's design looks very Bourbakist. Its typeclass hierarchy is Bourbaki's theory of
*structures* (algebraic, order and topological "mother structures", combined by
inheritance), and it states everything in maximal generality, as Bourbaki did. But Mathlib
is a *library*, not a *treatise*. It is ordered by dependency, not by pedagogy, and its
proofs are written for the machine and the maintainers.

That gap is where Nancago sits. We follow a human author's spine (Lang, and later others),
point at the library at each step, and write proofs a person can follow.

```lean
end Nancago.Primer
```

---
*Source: [`Nancago/Primer.lean`](../Nancago/Primer.lean), checked by Lean.*
