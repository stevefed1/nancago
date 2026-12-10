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

<pre>
<b>module</b>

<b>public</b> <b>import</b> Mathlib
</pre>

<pre>
@[expose] <b>public</b> <b>section</b>

<b>namespace</b> Nancago.FAQ

<b>open</b> Finset
</pre>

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

<pre>
<b>theorem</b> <a href="#decl-two-plus-two" title="FAQ.two_plus_two : 2 + 2 = 4">two_plus_two</a> : 2 + 2 = 4 := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
</pre>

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

<pre>
<b>example</b> (<span title="A : Prop">A</span> <span title="B : Prop">B</span> : Prop) (<span title="a : A">a</span> : <span title="A : Prop">A</span>) : <span title="A : Prop">A</span> ∨ <span title="B : Prop">B</span> := .inl <span title="a : A">a</span>
<b>example</b> (<span title="A : Prop">A</span> <span title="B : Prop">B</span> : Prop) (<span title="a : A">a</span> : <span title="A : Prop">A</span>) : <span title="A : Prop">A</span> ∨ <span title="B : Prop">B</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L669" title="Or.inl {a b : Prop} (h : a) : a ∨ b">Or.inl</a> <span title="a : A">a</span>
<b>example</b> : (<b>fun</b> <span title="x : ℕ">x</span> : ℕ =&gt; <span title="x : ℕ">x</span> + 1) = (<span title="x._@.2021293397._hygCtx._hyg.19 : ℕ">·</span> + 1) := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
</pre>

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

<pre>
<b>example</b> : Prop = Sort 0 := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
<b>example</b> : Type = Sort 1 := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
</pre>

<a id="4-is-i-finset-range-n-1-i-a-tuple"></a>

### 4. Is `∑ i ∈ Finset.range (n + 1), i` a tuple?

No. It is *binder notation* for $`\sum_{i=0}^{n} i`$: "sum over `i` in `range (n + 1)`
of `i`". The comma ends the binder, and the summand follows. Underneath it is a function
call: a finite set, and a function to sum over it.

<pre>
<b>example</b> (<span title="n : ℕ">n</span> : ℕ) :
    ∑ <span title="i : ℕ">i</span> ∈ <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Range.lean#L52" title="Finset.range (n : ℕ) : Finset ℕ">range</a> (<span title="n : ℕ">n</span> + 1), <span title="i : ℕ">i</span> = <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean#L61" title="Finset.sum {ι : Type u_1} {M : Type u_3} [AddCommMonoid M] (s : Finset ι) (f : ι → M) : M">Finset.sum</a> (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Range.lean#L52" title="Finset.range (n : ℕ) : Finset ℕ">range</a> (<span title="n : ℕ">n</span> + 1)) (<b>fun</b> <span title="i : ℕ">i</span> =&gt; <span title="i : ℕ">i</span>) := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>

<b>example</b> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Range.lean#L52" title="Finset.range (n : ℕ) : Finset ℕ">range</a> 4 = {0, 1, 2, 3} := <b>by</b> decide
</pre>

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

<pre>
<b>example</b> (<span title="n : ℕ">n</span> : ℕ) : <span title="n : ℕ">n</span> + 0 = <span title="n : ℕ">n</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>

<b>example</b> (<span title="n : ℕ">n</span> : ℕ) : 0 + <span title="n : ℕ">n</span> = <span title="n : ℕ">n</span> := <b>by</b>
  <i>-- n : ℕ</i>
  <i>-- ⊢ 0 + n = n</i>
  fail_if_success rfl  <i>-- `rfl` does not work here …</i>
  exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L90" title="zero_add {M : Type u_2} [AddZeroClass M] (a : M) : 0 + a = a">zero_add</a> <span title="n : ℕ">n</span>     <i>-- … the fact needs a proof by induction, which Mathlib provides</i>
  <i>-- ✓ goal closed</i>
</pre>

<a id="7-why-is-a-proof-of-written-as-a-pair-7-rfl"></a>

### 7. Why is a proof of `∃` written as a pair, `⟨7, rfl⟩`?

`∃` is an inductive type with one constructor, `Exists.intro (w : α) (h : p w)`. A proof
consists of a witness and evidence about that witness. `⟨…⟩` is shorthand for "the
constructor of the expected type", so `⟨7, rfl⟩` is `Exists.intro 7 rfl`. It is a
*dependent* pair, because the type of `rfl` here, `7 * 7 = 49`, depends on the value `7`.

<pre>
<b>example</b> : ∃ <span title="n : ℕ">n</span> : ℕ, <span title="n : ℕ">n</span> * <span title="n : ℕ">n</span> = 49 := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨</a>7, <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a><a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟩</a>
<b>example</b> : ∃ <span title="n : ℕ">n</span> : ℕ, <span title="n : ℕ">n</span> * <span title="n : ℕ">n</span> = 49 := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">Exists.intro</a> 7 <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
</pre>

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

<pre>
<b>example</b> (<span title="a : ℕ">a</span> <span title="b : ℕ">b</span> : ℕ) (<span title="h : a = b">h</span> : <span title="a : ℕ">a</span> = <span title="b : ℕ">b</span>) : <span title="a : ℕ">a</span> + 1 = <span title="b : ℕ">b</span> + 1 := <b>by</b>
  <i>-- a b : ℕ</i>
  <i>-- h : a = b</i>
  <i>-- ⊢ a + 1 = b + 1</i>
  rw [<span title="h : a = b">h</span>]
  <i>-- ✓ goal closed</i>
</pre>

<a id="9-how-can-rw-change-the-goal-and-still-prove-the-original-statement-what-is-the"></a>

### 9. How can `rw` change the goal and still prove the original statement? What is the `[…]`?

`rw` does not prove the goal. It **replaces** it with an equivalent goal. Given
`h : a = b`, a proof of `P[b]` gives a proof of `P[a]`, so it suffices to prove `P[b]`.
Tactic proofs mostly work backwards from the goal like this.

The brackets are a genuine list of equations. Each entry is a proof of some `a = b`: a
lemma name, a hypothesis, or a lemma applied to arguments, such as `gauss k`. `rw [e₁, e₂]`
is `rw [e₁]` followed by `rw [e₂]`, and the book shows the goal after each rule.
`rw [← e]` rewrites right-to-left.

<pre>
<b>example</b> (<span title="a : ℕ">a</span> <span title="b : ℕ">b</span> <span title="c : ℕ">c</span> : ℕ) (<span title="h₁ : a = b">h₁</span> : <span title="a : ℕ">a</span> = <span title="b : ℕ">b</span>) (<span title="h₂ : b = c">h₂</span> : <span title="b : ℕ">b</span> = <span title="c : ℕ">c</span>) : <span title="a : ℕ">a</span> + 0 = <span title="c : ℕ">c</span> := <b>by</b>
  <i>-- a b c : ℕ</i>
  <i>-- h₁ : a = b</i>
  <i>-- h₂ : b = c</i>
  <i>-- ⊢ a + 0 = c</i>
  rw [<a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L745" title="Nat.add_zero (n : ℕ) : n + 0 = n">Nat.add_zero</a>, <span title="h₁ : a = b">h₁</span>, <span title="h₂ : b = c">h₂</span>]
  <i>-- after rewriting with `Nat.add_zero`:</i>
  <i>--   ⊢ a = c</i>
  <i>-- after rewriting with `h₁`:</i>
  <i>--   ⊢ b = c</i>
  <i>-- after rewriting with `h₂`:</i>
  <i>--   ⊢ c = c</i>
  <i>-- ✓ goal closed (`rw` finishes by trying `rfl`)</i>
</pre>

<a id="10-ring-just-says-ring-what-does-it-actually-prove-and-why-trust-it"></a>

### 10. `ring` just says "ring". What does it actually prove, and why trust it?

It proves whatever goal is in front of it, provided the goal is an identity in a
commutative ring. The goal comment just above `ring` tells you what that identity is.
`ring` normalises both sides to a canonical polynomial and compares them.

You do not have to trust it. Every tactic is a program that *constructs a proof term*,
and Lean's kernel checks the term. A buggy tactic can fail, but it cannot sneak a false
proof past the kernel.

<pre>
<b>example</b> (<span title="k : ℕ">k</span> : ℕ) : <span title="k : ℕ">k</span> * (<span title="k : ℕ">k</span> + 1) + 2 * (<span title="k : ℕ">k</span> + 1) = (<span title="k : ℕ">k</span> + 1) * (<span title="k : ℕ">k</span> + 2) := <b>by</b>
  <i>-- k : ℕ</i>
  <i>-- ⊢ k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2)</i>
  ring
  <i>-- ✓ goal closed</i>
</pre>

<a id="11-is-there-sequencing-sugar-like-do-or-in-haskell"></a>

### 11. Is there sequencing sugar, like `do` or `;` in Haskell?

Yes: a `by` block *is* the sugar. It behaves like a `do` block in a monad whose state is
the list of open goals. A newline or `;` sequences two tactics. `t₁ <;> t₂` runs `t₂` on
**every** goal produced by `t₁`. That is like `>>=` fanned out over a list of goals.

<pre>
<b>example</b> (<span title="p : Prop">p</span> <span title="q : Prop">q</span> : Prop) (<span title="hp : p">hp</span> : <span title="p : Prop">p</span>) (<span title="hq : q">hq</span> : <span title="q : Prop">q</span>) : <span title="p : Prop">p</span> ∧ <span title="q : Prop">q</span> := <b>by</b>
  <i>-- p q : Prop</i>
  <i>-- hp : p</i>
  <i>-- hq : q</i>
  <i>-- ⊢ p ∧ q</i>
  constructor &lt;;&gt; assumption
  <i>-- ✓ goal closed</i>
</pre>

<a id="12-where-do-hypotheses-like-hsq-and-hpos-get-used-they-are-never-mentioned"></a>

### 12. Where do hypotheses like `hsq` and `hpos` get used? They are never mentioned.

Hypotheses live in the **context**, which every tactic can read, like a `Reader`
environment. Nothing is passed on a stack. Automation such as `linarith`, `simp [*]`, or
`assumption` searches the context itself. To make the dependencies visible, restrict
the search with `linarith only [h₁, h₂]`.

<pre>
<b>example</b> (<span title="x : ℝ">x</span> : ℝ) (<span title="h₁ : 1 &lt; x">h₁</span> : 1 &lt; <span title="x : ℝ">x</span>) (<span title="h₂ : x &lt; 3">h₂</span> : <span title="x : ℝ">x</span> &lt; 3) (<span title="_unused : x ≠ 7">_unused</span> : <span title="x : ℝ">x</span> ≠ 7) : 0 &lt; <span title="x : ℝ">x</span> - 1 ∧ <span title="x : ℝ">x</span> - 1 &lt; 2 := <b>by</b>
  <i>-- x : ℝ</i>
  <i>-- h₁ : 1 &lt; x</i>
  <i>-- h₂ : x &lt; 3</i>
  <i>-- _unused : x ≠ 7</i>
  <i>-- ⊢ 0 &lt; x - 1 ∧ x - 1 &lt; 2</i>
  constructor
  <i>-- case left</i>
  <i>-- ⊢ 0 &lt; x - 1</i>
  <i>--</i>
  <i>-- case right</i>
  <i>-- ⊢ x - 1 &lt; 2</i>
  · linarith only [<span title="h₁ : 1 &lt; x">h₁</span>]
    <i>-- ✓ goal closed</i>
  · linarith only [<span title="h₂ : x &lt; 3">h₂</span>]
    <i>-- ✓ goal closed</i>
</pre>

<a id="13-what-does-do-and-what-if-the-cases-came-out-in-the-other-order"></a>

### 13. What does `·` do, and what if the cases came out in the other order?

`·` focuses on the *first* remaining goal, and the tactics under it must close that goal
completely. Cases are handled in the order the previous tactic produced them. If we
factor $`x^2 - 4`$ as $`(x+2)(x-2)`$ instead, `rcases` yields `x + 2 = 0` first. Bullets that
say the same thing, as below, work in either order.

<pre>
<b>example</b> (<span title="x : ℝ">x</span> : ℝ) (<span title="hsq : x ^ 2 = 4">hsq</span> : <span title="x : ℝ">x</span> ^ 2 = 4) (<span title="hpos : 0 &lt; x">hpos</span> : 0 &lt; <span title="x : ℝ">x</span>) : <span title="x : ℝ">x</span> = 2 := <b>by</b>
  <i>-- x : ℝ</i>
  <i>-- hsq : x ^ 2 = 4</i>
  <i>-- hpos : 0 &lt; x</i>
  <i>-- ⊢ x = 2</i>
  <b>have</b> <span title="factored : (x + 2) * (x - 2) = 0">factored</span> : (<span title="x : ℝ">x</span> + 2) * (<span title="x : ℝ">x</span> - 2) = 0 := <b>by</b> ring_nf; linarith
  <i>-- factored : (x + 2) * (x - 2) = 0</i>
  <i>-- ⊢ x = 2</i>
  rcases <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L293" title="mul_eq_zero {M₀ : Type u_1} [MulZeroClass M₀] [NoZeroDivisors M₀] {a b : M₀} : a * b = 0 ↔ a = 0 ∨ b = 0">mul_eq_zero</a>.mp <span title="factored : (x + 2) * (x - 2) = 0">factored</span> <b>with</b> <span title="h : x + 2 = 0">h</span> | <span title="h : x - 2 = 0">h</span>
  <i>-- case inl</i>
  <i>-- h : x + 2 = 0</i>
  <i>-- ⊢ x = 2</i>
  <i>--</i>
  <i>-- case inr</i>
  <i>-- h : x - 2 = 0</i>
  <i>-- ⊢ x = 2</i>
  · linarith
    <i>-- ✓ goal closed</i>
  · linarith
    <i>-- ✓ goal closed</i>
</pre>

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

<pre>
<b>example</b> (<span title="A : Prop">A</span> <span title="B : Prop">B</span> : Prop) : <span title="A : Prop">A</span> ∨ <span title="B : Prop">B</span> → <span title="B : Prop">B</span> ∨ <span title="A : Prop">A</span> := <b>by</b> grind

<b>example</b> (<span title="x : ℝ">x</span> : ℝ) (<span title="hsq : x ^ 2 = 4">hsq</span> : <span title="x : ℝ">x</span> ^ 2 = 4) (<span title="hpos : 0 &lt; x">hpos</span> : 0 &lt; <span title="x : ℝ">x</span>) : <span title="x : ℝ">x</span> = 2 := <b>by</b>
  <i>-- x : ℝ</i>
  <i>-- hsq : x ^ 2 = 4</i>
  <i>-- hpos : 0 &lt; x</i>
  <i>-- ⊢ x = 2</i>
  fail_if_success grind  <i>-- `grind` fails on this nonlinear goal …</i>
  nlinarith              <i>-- … `nlinarith` proves it</i>
  <i>-- ✓ goal closed</i>

<b>end</b> Nancago.FAQ

<b>end</b>
</pre>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/FAQ.lean`](../Nancago/FAQ.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
