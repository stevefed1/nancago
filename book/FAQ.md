<!-- Generated from Nancago/FAQ.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# Questions and answers

Questions that came up while reading the [Primer](Primer.md), with short answers. Like
the rest of the book, this page is a Lean file, so every example below is checked. Where
an answer says "this does *not* work", the code uses `fail_if_success`, which makes Lean
verify that a tactic fails.

<a id="contents"></a>

## Contents

- [Syntax](#syntax)
  - [1. What do `:` and `:=` mean?](#1-what-do-and-mean)
    - [`two_plus_two`](#decl-two-plus-two)
  - [2. What are `.inl` and `.inr`, and why does `.` mean so many things?](#2-what-are-inl-and-inr-and-why-does-mean-so-many-things)
  - [3. What do `@`, `Sort u`, and the comma in `∀ {α : Sort u} {a : α}, a = a` mean?](#3-what-do-sort-u-and-the-comma-in-sort-u-a-a-a-mean)
  - [4. Is `∑ i ∈ Finset.range (n + 1), i` a tuple?](#4-is-i-finset-range-n-1-i-a-tuple)
- [Proofs as programs](#proofs-as-programs)
  - [5. Propositions are types and proofs are values. How should I think about that?](#5-propositions-are-types-and-proofs-are-values-how-should-i-think-about-that)
  - [6. What is `rfl`, and when does it work?](#6-what-is-rfl-and-when-does-it-work)
  - [7. Why is a proof of `∃` written as a pair, `⟨7, rfl⟩`?](#7-why-is-a-proof-of-written-as-a-pair-7-rfl)
- [Tactics](#tactics)
  - [8. Without an editor, how do I see what a tactic proof is doing?](#8-without-an-editor-how-do-i-see-what-a-tactic-proof-is-doing)
  - [9. How can `rw` change the goal and still prove the original statement? What is the `[…]`?](#9-how-can-rw-change-the-goal-and-still-prove-the-original-statement-what-is-the)
  - [10. `ring` just says "ring". What does it actually prove, and why trust it?](#10-ring-just-says-ring-what-does-it-actually-prove-and-why-trust-it)
  - [11. Is there sequencing sugar, like `do` or `;` in Haskell?](#11-is-there-sequencing-sugar-like-do-or-in-haskell)
  - [12. Where do hypotheses like `hsq` and `hpos` get used? They are never mentioned.](#12-where-do-hypotheses-like-hsq-and-hpos-get-used-they-are-never-mentioned)
  - [13. What does `·` do, and what if the cases came out in the other order?](#13-what-does-do-and-what-if-the-cases-came-out-in-the-other-order)
  - [14. Is `grind` a tactic? Which automation should I reach for?](#14-is-grind-a-tactic-which-automation-should-i-reach-for)

```lean
module

public import Mathlib
```

```lean
@[expose] public section

namespace Nancago.FAQ

open Finset
```

<sub>[↑ contents](#contents)</sub>

<a id="syntax"></a>

## Syntax

<a id="1-what-do-and-mean"></a>

### 1. What do `:` and `:=` mean?

`theorem name (params) : statement := proof`. **`:` means "has type"**, like Haskell's
`::`, and the statement *is* a type. **`:=` means "is defined as"**, like Haskell's `=`,
and the proof is a value of that type. Lean writes a signature and its definition on one
line. `example` is a nameless `theorem`.

<a id="decl-two-plus-two"></a>

```lean
theorem two_plus_two : 2 + 2 = 4 := rfl
```

<a id="2-what-are-inl-and-inr-and-why-does-mean-so-many-things"></a>

### 2. What are `.inl` and `.inr`, and why does `.` mean so many things?

`Or.inl : A → A ∨ B` and `Or.inr : B → A ∨ B` are the two constructors of `Or`, Lean's
version of `Left` and `Right` for `Either`. The names mean "inject left/right".

The dot does several unrelated jobs, distinguished by spacing and position:

| written | meaning |
|---|---|
| `Or.inl` | a namespaced name: `inl` in namespace `Or` |
| `.inl a` | `inl` looked up in the namespace of the *expected type*; here `Or.inl a` |
| `h.mp`, `f.eval z` | dot notation: `Iff.mp h`, `Polynomial.eval z f` (from the type) |
| `· tac` | (middle dot, `\.`) a bullet that focuses on one goal |
| `(· + 1)` | a placeholder: shorthand for `fun x => x + 1` |

```lean
example (A B : Prop) (a : A) : A ∨ B := .inl a
example (A B : Prop) (a : A) : A ∨ B := Or.inl a
example : (fun x : ℕ => x + 1) = (· + 1) := rfl
```

<a id="3-what-do-sort-u-and-the-comma-in-sort-u-a-a-a-mean"></a>

### 3. What do `@`, `Sort u`, and the comma in `∀ {α : Sort u} {a : α}, a = a` mean?

That is the full type of `rfl`, printed by `#check @rfl`.

* **`@`** makes the implicit arguments visible. Usually you write `rfl`, and Lean infers
  `α` and `a`.
* **The comma** ends a list of binders, as in "for all $`x`$, $`P(x)`$". It plays the same
  role in `∃ x, P x`, `fun x => …` (where it is spelled `=>`), and `∑ i ∈ s, f i`.
* **`{…}`** marks implicit arguments, and `(…)` explicit ones.
* **`Sort u`** is a universe, the type of a family of types. `Sort 0 = Prop`,
  `Sort 1 = Type`, `Sort 2 = Type 1`, and so on. Each level lives in the next, so no type
  contains itself; `Type : Type` would allow Russell's paradox. Lemmas stated for
  `Sort u` work for propositions and data alike.

```lean
example : Prop = Sort 0 := rfl
example : Type = Sort 1 := rfl
```

<a id="4-is-i-finset-range-n-1-i-a-tuple"></a>

### 4. Is `∑ i ∈ Finset.range (n + 1), i` a tuple?

No. It is *binder notation* for $`\sum_{i=0}^{n} i`$: "sum over `i` in `range (n + 1)`
of `i`". The comma ends the binder, and the summand follows. Underneath it is a function
call: a finite set, and a function to sum over it.

```lean
example (n : ℕ) :
    ∑ i ∈ range (n + 1), i = Finset.sum (range (n + 1)) (fun i => i) := rfl

example : range 4 = {0, 1, 2, 3} := by decide
```

<sub>[↑ contents](#contents)</sub>

<a id="proofs-as-programs"></a>

## Proofs as programs

<a id="5-propositions-are-types-and-proofs-are-values-how-should-i-think-about-that"></a>

### 5. Propositions are types and proofs are values. How should I think about that?

Read `h : P` as "`h` is evidence for `P`". A type is a specification, and a value meeting
it is evidence that the specification can be met. The logical connectives are just the
type constructors you already know:

| logic | type | Haskell |
|---|---|---|
| $`A \Rightarrow B`$ | `A → B` | function |
| $`A \land B`$ | `A ∧ B` | pair `(a, b)` |
| $`A \lor B`$ | `A ∨ B` | `Either a b` |
| false | `False` | `Void` |
| $`\forall x, P(x)`$ | `∀ x, P x` | function whose result type depends on `x` |
| $`\exists x, P(x)`$ | `∃ x, P x` | pair whose second type depends on the first value |

Checking a proof is then just type checking. That is why a small kernel can check all of
Mathlib, and why we can audit a claimed proof mechanically.

<a id="6-what-is-rfl-and-when-does-it-work"></a>

### 6. What is `rfl`, and when does it work?

`rfl : a = a`. Lean accepts it for `a = b` when `a` and `b` are *definitionally equal*:
unfolding definitions and computing makes them identical. `+` on `ℕ` recurses on its
second argument, so `n + 0` computes to `n`, but `0 + n` is stuck when `n` is a variable.

```lean
example (n : ℕ) : n + 0 = n := rfl

example (n : ℕ) : 0 + n = n := by
  -- n : ℕ
  -- ⊢ 0 + n = n
  fail_if_success rfl  -- `rfl` does not work here …
  exact zero_add n     -- … the fact needs a proof by induction, which Mathlib provides
  -- ✓ goal closed
```

<a id="7-why-is-a-proof-of-written-as-a-pair-7-rfl"></a>

### 7. Why is a proof of `∃` written as a pair, `⟨7, rfl⟩`?

`∃` is an inductive type with one constructor, `Exists.intro (w : α) (h : p w)`. A proof
consists of a witness and evidence about that witness. `⟨…⟩` is shorthand for "the
constructor of the expected type", so `⟨7, rfl⟩` is `Exists.intro 7 rfl`. It is a
*dependent* pair, because the type of `rfl` here, `7 * 7 = 49`, depends on the value `7`.

```lean
example : ∃ n : ℕ, n * n = 49 := ⟨7, rfl⟩
example : ∃ n : ℕ, n * n = 49 := Exists.intro 7 rfl
```

<sub>[↑ contents](#contents)</sub>

<a id="tactics"></a>

## Tactics

<a id="8-without-an-editor-how-do-i-see-what-a-tactic-proof-is-doing"></a>

### 8. Without an editor, how do I see what a tactic proof is doing?

Read the comments under each tactic line in this book. `scripts/weave.py` asks Lean for
the goal state after every tactic and prints it there. Only new hypotheses are shown,
followed by the goal after `⊢`. The example below shows the format. You can also insert
`trace_state` into a proof and run `lake env lean <file>`, which prints the state
at that point.

```lean
example (a b : ℕ) (h : a = b) : a + 1 = b + 1 := by
  -- a b : ℕ
  -- h : a = b
  -- ⊢ a + 1 = b + 1
  rw [h]
  -- ✓ goal closed
```

<a id="9-how-can-rw-change-the-goal-and-still-prove-the-original-statement-what-is-the"></a>

### 9. How can `rw` change the goal and still prove the original statement? What is the `[…]`?

`rw` does not prove the goal. It **replaces** it with an equivalent goal. Given
`h : a = b`, a proof of `P[b]` gives a proof of `P[a]`, so it suffices to prove `P[b]`.
Tactic proofs mostly work backwards from the goal like this.

The brackets are a genuine list of equations. Each entry is a proof of some `a = b`: a
lemma name, a hypothesis, or a lemma applied to arguments, such as `gauss k`. `rw [e₁, e₂]`
is `rw [e₁]` followed by `rw [e₂]`, and the book shows the goal after each rule.
`rw [← e]` rewrites right-to-left.

```lean
example (a b c : ℕ) (h₁ : a = b) (h₂ : b = c) : a + 0 = c := by
  -- a b c : ℕ
  -- h₁ : a = b
  -- h₂ : b = c
  -- ⊢ a + 0 = c
  rw [Nat.add_zero, h₁, h₂]
  -- after rewriting with `Nat.add_zero`:
  --   ⊢ a = c
  -- after rewriting with `h₁`:
  --   ⊢ b = c
  -- after rewriting with `h₂`:
  --   ⊢ c = c
  -- ✓ goal closed (`rw` finishes by trying `rfl`)
```

<a id="10-ring-just-says-ring-what-does-it-actually-prove-and-why-trust-it"></a>

### 10. `ring` just says "ring". What does it actually prove, and why trust it?

It proves whatever goal is in front of it, provided the goal is an identity in a
commutative ring. The goal comment just above `ring` tells you what that identity is.
`ring` normalises both sides to a canonical polynomial and compares them.

You do not have to trust it. Every tactic is a program that *constructs a proof term*,
and Lean's kernel checks the term. A buggy tactic can fail, but it cannot sneak a false
proof past the kernel.

```lean
example (k : ℕ) : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by
  -- k : ℕ
  -- ⊢ k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2)
  ring
  -- ✓ goal closed
```

<a id="11-is-there-sequencing-sugar-like-do-or-in-haskell"></a>

### 11. Is there sequencing sugar, like `do` or `;` in Haskell?

Yes: a `by` block *is* the sugar. It behaves like a `do` block in a monad whose state is
the list of open goals. A newline or `;` sequences two tactics. `t₁ <;> t₂` runs `t₂` on
**every** goal produced by `t₁`. That is like `>>=` fanned out over a list of goals.

```lean
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  -- p q : Prop
  -- hp : p
  -- hq : q
  -- ⊢ p ∧ q
  constructor <;> assumption
  -- ✓ goal closed
```

<a id="12-where-do-hypotheses-like-hsq-and-hpos-get-used-they-are-never-mentioned"></a>

### 12. Where do hypotheses like `hsq` and `hpos` get used? They are never mentioned.

Hypotheses live in the **context**, which every tactic can read, like a `Reader`
environment. Nothing is passed on a stack. Automation such as `linarith`, `simp [*]`, or
`assumption` searches the context itself. To make the dependencies visible, restrict
the search with `linarith only [h₁, h₂]`.

```lean
example (x : ℝ) (h₁ : 1 < x) (h₂ : x < 3) (_unused : x ≠ 7) : 0 < x - 1 ∧ x - 1 < 2 := by
  -- x : ℝ
  -- h₁ : 1 < x
  -- h₂ : x < 3
  -- _unused : x ≠ 7
  -- ⊢ 0 < x - 1 ∧ x - 1 < 2
  constructor
  -- case left
  -- ⊢ 0 < x - 1
  --
  -- case right
  -- ⊢ x - 1 < 2
  · linarith only [h₁]
    -- ✓ goal closed
  · linarith only [h₂]
    -- ✓ goal closed
```

<a id="13-what-does-do-and-what-if-the-cases-came-out-in-the-other-order"></a>

### 13. What does `·` do, and what if the cases came out in the other order?

`·` focuses on the *first* remaining goal, and the tactics under it must close that goal
completely. Cases are handled in the order the previous tactic produced them. If we
factor $`x^2 - 4`$ as $`(x+2)(x-2)`$ instead, `rcases` yields `x + 2 = 0` first. Bullets that
say the same thing, as below, work in either order.

```lean
example (x : ℝ) (hsq : x ^ 2 = 4) (hpos : 0 < x) : x = 2 := by
  -- x : ℝ
  -- hsq : x ^ 2 = 4
  -- hpos : 0 < x
  -- ⊢ x = 2
  have factored : (x + 2) * (x - 2) = 0 := by ring_nf; linarith
  -- factored : (x + 2) * (x - 2) = 0
  -- ⊢ x = 2
  rcases mul_eq_zero.mp factored with h | h
  -- case inl
  -- h : x + 2 = 0
  -- ⊢ x = 2
  --
  -- case inr
  -- h : x - 2 = 0
  -- ⊢ x = 2
  · linarith
    -- ✓ goal closed
  · linarith
    -- ✓ goal closed
```

<a id="14-is-grind-a-tactic-which-automation-should-i-reach-for"></a>

### 14. Is `grind` a tactic? Which automation should I reach for?

Yes. `grind` is Lean's newer general-purpose automation, in the style of an SMT solver.
It is strong on equational reasoning and case analysis, and weaker on nonlinear
arithmetic. A rough guide:

| goal | tactic |
|---|---|
| polynomial identity | `ring` |
| linear (in)equalities from hypotheses | `linarith` |
| (in)equalities needing products of hypotheses | `nlinarith` |
| `0 < e`, `0 ≤ e` | `positivity` |
| numerical facts | `norm_num` |
| unfold definitions, apply simp lemmas | `simp` |
| logic, equalities, case splits | `grind` |
| don't know the lemma name | `exact?`, `apply?` |

```lean
example (A B : Prop) : A ∨ B → B ∨ A := by grind

example (x : ℝ) (hsq : x ^ 2 = 4) (hpos : 0 < x) : x = 2 := by
  -- x : ℝ
  -- hsq : x ^ 2 = 4
  -- hpos : 0 < x
  -- ⊢ x = 2
  fail_if_success grind  -- `grind` fails on this nonlinear goal …
  nlinarith              -- … `nlinarith` proves it
  -- ✓ goal closed

end Nancago.FAQ

end
```

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/FAQ.lean`](../Nancago/FAQ.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
