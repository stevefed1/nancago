<!-- Generated from Nancago/Primer.lean by scripts/weave.py. Edit the .lean file, not this one. -->

# A Lean primer for mathematicians who know Haskell

This chapter is a *literate* Lean file. The prose you are reading lives in comments
inside `Nancago/Primer.lean`, and every code block was checked by Lean when the book
was built. Nothing here is pseudocode. (The one excerpt quoted from Mathlib, in §10, is
verbatim and checked by Mathlib's own build.)

**How to read the code blocks.** The `--` comments directly under each tactic line are
not written by hand. They are the *goal state* Lean computed at that point, extracted
when the book was built: what an editor would show beside the proof. §3 explains them.

It assumes you know a typed functional language (Haskell) and some undergraduate
mathematics, and it aims to answer one question: **what does mathematics look like
when it is a program?**

<a id="contents"></a>

## Contents

- [1. Propositions are types, proofs are programs](#1-propositions-are-types-proofs-are-programs)
  - [Anatomy of a declaration](#anatomy-of-a-declaration)
    - [`const_proof`](#decl-const-proof): "$`A \Rightarrow (B \Rightarrow A)`$", proved by Haskell's `const`.
- [2. Dependent types: quantifiers as functions and pairs](#2-dependent-types-quantifiers-as-functions-and-pairs)
  - [`add_zero'`](#decl-add-zero)
  - [`gauss`](#decl-gauss)
- [3. Tactics: writing proofs interactively](#3-tactics-writing-proofs-interactively)
- [4. Typeclasses and the algebraic hierarchy](#4-typeclasses-and-the-algebraic-hierarchy)
  - [`diff_of_squares`](#decl-diff-of-squares): Stated once, for every commutative ring.
- [5. Coercions: $`\mathbb N \subset \mathbb Z \subset \mathbb Q \subset \mathbb R \subset \mathbb C`$](#5-coercions)
- [6. Total functions and junk values](#6-total-functions-and-junk-values)
- [7. Sets, subtypes and structures](#7-sets-subtypes-and-structures)
- [8. Filters: how Mathlib says "limit"](#8-filters-how-mathlib-says-limit)
- [9. Classical logic, `noncomputable`, and axioms](#9-classical-logic-noncomputable-and-axioms)
- [10. Reading real Mathlib: the Fundamental Theorem of Algebra](#10-reading-real-mathlib-the-fundamental-theorem-of-algebra)
  - [`fta`](#decl-fta): **Fundamental Theorem of Algebra.** A non-constant complex polynomial has a root.
- [11. Finding your way around Mathlib](#11-finding-your-way-around-mathlib)
- [12. What "all of mathematics" looks like as a codebase](#12-what-all-of-mathematics-looks-like-as-a-codebase)

<pre>
<b>module</b>

<b>public</b> <b>import</b> Mathlib
</pre>

<pre>
@[expose] <b>public</b> <b>section</b>

<b>namespace</b> Nancago.Primer

<b>open</b> Filter Topology Polynomial
</pre>

<sub>[↑ contents](#contents)</sub>

<a id="1-propositions-are-types-proofs-are-programs"></a>

## 1. Propositions are types, proofs are programs

In Haskell, `const :: a -> b -> a` is a program. Under the Curry–Howard
correspondence, the *type* `a -> b -> a` can be read as the proposition
"$`A`$ implies ($`B`$ implies $`A`$)", and `const` as its proof.

Haskell only lets you squint at this. Lean builds it in. There is a type `Prop` of
propositions; each `p : Prop` is itself a type, and a *proof* of `p` is a term `h : p`.
A `theorem` is a definition whose type happens to be a proposition.

<a id="anatomy-of-a-declaration"></a>

### Anatomy of a declaration

Every theorem in this primer has the same shape:

```
theorem const_proof (A B : Prop) : A → B → A := fun a _ => a
--      name        parameters    : statement := proof
```

* **`:` means "has type"**, like Haskell's `::`. What follows it is the *statement*,
  which is the type of the proof.
* **`:=` means "is defined as"**, like Haskell's `=`. What follows it is the *proof*,
  the value of that type.
* **Parameters** in parentheses, before the colon, are named arguments that can be used
  in both the statement and the proof.

So Lean puts a Haskell type signature and its definition on one line. The Haskell
equivalent of the declaration above is

```haskell
constProof :: a -> b -> a
constProof = \a _ -> a
```

`example` is a `theorem` with no name: Lean checks it and then discards it. `def` is used
for definitions that are data rather than proofs.

<a id="decl-const-proof"></a>

"$`A \Rightarrow (B \Rightarrow A)`$", proved by Haskell's `const`.

<pre>
<b>theorem</b> <a href="#decl-const-proof" title="Primer.const_proof (A B : Prop) : A → B → A">const_proof</a> (<span title="A : Prop">A</span> <span title="B : Prop">B</span> : Prop) : <span title="A : Prop">A</span> → <span title="B : Prop">B</span> → <span title="A : Prop">A</span> := <b>fun</b> <span title="a : A">a</span> _ =&gt; <span title="a : A">a</span>
</pre>

**Reading the code.** `fun a _ => a` is Haskell's `\a _ -> a`. The `_` is an argument
that is ignored. `→` is `->`, and it associates to the right: `A → B → A` means
`A → (B → A)`.

The logical connectives are ordinary data types. `∧` is a pair, `∨` is `Either`,
`False` is the empty type `Void`, and `¬A` is *defined* as `A → False`. A proof by
cases is pattern matching:

<pre>
<b>example</b> (<span title="A : Prop">A</span> <span title="B : Prop">B</span> : Prop) : <span title="A : Prop">A</span> ∧ <span title="B : Prop">B</span> → <span title="B : Prop">B</span> ∧ <span title="A : Prop">A</span> := <b>fun</b> ⟨<span title="a : A">a</span>, <span title="b : B">b</span>⟩ =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L653" title="And.intro {a b : Prop} (left : a) (right : b) : a ∧ b">⟨b, a⟩</a>

<b>example</b> (<span title="A : Prop">A</span> <span title="B : Prop">B</span> : Prop) : <span title="A : Prop">A</span> ∨ <span title="B : Prop">B</span> → <span title="B : Prop">B</span> ∨ <span title="A : Prop">A</span>
  | .inl <span title="a : A">a</span> =&gt; .inr <span title="a : A">a</span>
  | .inr <span title="b : B">b</span> =&gt; .inl <span title="b : B">b</span>

<b>example</b> (<span title="A : Prop">A</span> : Prop) : <span title="A : Prop">A</span> → ¬¬<span title="A : Prop">A</span> := <b>fun</b> <span title="a : A">a</span> <span title="notA : ¬A">notA</span> =&gt; <span title="notA : ¬A">notA</span> <span title="a : A">a</span>
</pre>

**Reading the code.**

* **`⟨a, b⟩`** is the *anonymous constructor*. Angle brackets build any value whose type
  has exactly one constructor, and Lean works out which constructor from the expected
  type. After `fun`, the same brackets *pattern-match*. Here `⟨b, a⟩` means
  `And.intro b a`. It is like a Haskell tuple, but it works for any single-constructor
  type.
* **`.inl` / `.inr`** are the two constructors of `Or`, Lean's version of `Left` and
  `Right` for `Either`. The names mean "inject left/right":
  `Or.inl : A → A ∨ B` and `Or.inr : B → A ∨ B`. The leading dot tells Lean to look the
  name up in the namespace of the expected type. Here the expected type is `Or`, so
  `.inl a` means `Or.inl a`. (Lean's actual `Either`, for data, is `Sum`, with
  constructors `Sum.inl` and `Sum.inr`.)
* **The `|` lines** define by pattern matching, like Haskell's equations. The argument
  being matched is the `A ∨ B` after the colon, so it never needs a name.
* **`¬¬A`** unfolds to `(A → False) → False`. The proof takes `a : A` and
  `notA : A → False`, and applies one to the other.

One crucial difference from data: **proofs are irrelevant**. Any two proofs of the same
proposition are equal, and Lean knows it definitionally. The kernel cares *that* a
proof exists, never *which* one. (This project cares which one, because our second goal
is explanation.)

<pre>
<b>example</b> (<span title="p : Prop">p</span> : Prop) (<span title="h₁ : p">h₁</span> <span title="h₂ : p">h₂</span> : <span title="p : Prop">p</span>) : <span title="h₁ : p">h₁</span> = <span title="h₂ : p">h₂</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
</pre>

**Reading the code.**

* **`rfl`** ("reflexivity") is the proof that `a = a`. In Haskell terms it is
  `Refl :: a :~: a` from `Data.Type.Equality`. Asking Lean for its full type
  (`#check @rfl`) gives `∀ {α : Sort u} {a : α}, a = a`. Piece by piece:
  * **`@rfl`** means "`rfl` with its implicit arguments made explicit". You normally
    write plain `rfl` and Lean fills them in.
  * **`∀ binders, body`**: the comma ends the binders, exactly as in "for all $`x`$,
    $`P(x)`$". The same comma appears in `∃ x, …` and `∑ i ∈ s, …`.
  * **Curly braces** mark *implicit* arguments, which Lean infers from context.
  * **`Sort u`** is "the type of types, at level `u`". Lean has a hierarchy:
    `Sort 0` is `Prop` (propositions), `Sort 1` is `Type` (data such as `ℕ`),
    `Sort 2` is `Type 1` (the type of `Type`), and so on. `Prop : Type` and
    `Type : Type 1`. The hierarchy exists because `Type : Type` would allow Russell's
    paradox. `rfl` is stated for every `Sort u`, so it works for equalities between
    numbers, functions, types, or proofs.
* **When `rfl` works.** Lean accepts `rfl` as a proof of `a = b` whenever `a` and `b` are
  *definitionally equal*: unfolding definitions and computing turns them into the same
  term. Here the kernel's built-in proof-irrelevance rule makes `h₁` and `h₂`
  definitionally equal.
* **`h₁`, `h₂`** are ordinary identifiers; subscripts are just Unicode characters (type
  `h\1` in the editor). By convention, `h` names a hypothesis.

<sub>[↑ contents](#contents)</sub>

<a id="2-dependent-types-quantifiers-as-functions-and-pairs"></a>

## 2. Dependent types: quantifiers as functions and pairs

Haskell's types can mention other types; Lean's types can mention *values*. That
one extra freedom is what lets types express mathematics.

* A proof of $`\forall n, P(n)`$ is a **function** that takes `n` and returns a proof of
  `P n`. The *type* of the output depends on the *value* of the input. This is a
  dependent function type, written `(n : ℕ) → P n` or `∀ n, P n`.
* A proof of $`\exists x, P(x)`$ is a **pair**: a witness and a proof about it.
* Equality `a = b` is itself a type. `rfl` inhabits `a = a`, and Lean accepts `rfl` for
  `a = b` whenever `a` and `b` compute to the same thing.

<a id="decl-add-zero"></a>

<pre>
<b>theorem</b> <a href="#decl-add-zero" title="Primer.add_zero' (n : ℕ) : n + 0 = n">add_zero'</a> : ∀ <span title="n : ℕ">n</span> : ℕ, <span title="n : ℕ">n</span> + 0 = <span title="n : ℕ">n</span> := <b>fun</b> _ =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>

<b>example</b> : ∃ <span title="n : ℕ">n</span> : ℕ, <span title="n : ℕ">n</span> * <span title="n : ℕ">n</span> = 49 := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">⟨7, rfl⟩</a>

<b>example</b> : ∃ <span title="n : ℕ">n</span> : ℕ, <span title="n : ℕ">n</span> * <span title="n : ℕ">n</span> = 49 := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L339" title="Exists.intro {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Exists p">Exists.intro</a> 7 <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
</pre>

<sub>**Uses from Mathlib:** [`rfl`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343 "rfl {α : Sort u} {a : α} : a = a")</sub>

**Reading the code.**

* **`fun _ => rfl`.** For each `n`, `n + 0` *computes* to `n`, because `+` on `ℕ` is
  defined by recursion on its **second** argument: `n + 0 = n` and
  `n + (m+1) = (n + m) + 1`.
* **`0 + n = n` is different.** It is *not* provable by `rfl`: with `n` a variable, the
  recursion is stuck, so Lean cannot compute. It needs a proof by induction (Mathlib's
  `zero_add`). The distinction between what holds by computation (*definitional*
  equality) and what needs an argument (*propositional* equality) comes up constantly.
* **Why `∃` is a pair.** `∃` is not built into Lean. It is an ordinary inductive type
  with a single constructor:

      inductive Exists {α : Sort u} (p : α → Prop) : Prop
        | intro (w : α) (h : p w) : Exists p

  To prove `∃ n, n * n = 49` you call `Exists.intro` with a witness `w := 7` and a proof
  `h : 7 * 7 = 49`. That is the second example. `⟨7, rfl⟩` is the anonymous-constructor
  shorthand for the same call. The *type* of the second component depends on the
  *value* of the first, which makes this a **dependent pair**, not a Haskell tuple. The
  nearest Haskell analogue is an existential type, `data Exists p = forall w. Intro (p w)`,
  except that here the witness is a value, not a type. `rfl` works as the second
  component because `7 * 7` computes to `49`.

Induction is structural recursion: a proof of `P (n + 1)` may call the proof of `P n`.
Here is $`2 \sum_{i=0}^{n} i = n(n+1)`$, written as a recursive function:

<a id="decl-gauss"></a>

<pre>
<b>theorem</b> <a href="#decl-gauss" title="Primer.gauss (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1)">gauss</a> : ∀ <span title="n : ℕ">n</span> : ℕ, 2 * (∑ <span title="i : ℕ">i</span> ∈ <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Range.lean#L52" title="Finset.range (n : ℕ) : Finset ℕ">Finset.range</a> (<span title="n : ℕ">n</span> + 1), <span title="i : ℕ">i</span>) = <span title="n : ℕ">n</span> * (<span title="n : ℕ">n</span> + 1)
  | 0 =&gt; <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
  | <span title="k : ℕ">k</span> + 1 =&gt; <b>by</b>
    <i>-- k : ℕ</i>
    <i>-- ⊢ 2 * ∑ i ∈ Finset.range (k + 1 + 1), i = (k + 1) * (k + 1 + 1)</i>
    rw [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L559" title="Finset.sum_range_succ {M : Type u_4} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ∑ x ∈ Finset.range (n + 1), f x = ∑ x ∈ Finset.range n, f x + f n">Finset.sum_range_succ</a>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L91" title="mul_add {R : Type v} [Mul R] [Add R] [LeftDistribClass R] (a b c : R) : a * (b + c) = a * b + a * c">mul_add</a>, <span title="gauss : ∀ (n : ℕ), 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1)">gauss</span> <span title="k : ℕ">k</span>]  <i>-- `gauss k` is the inductive hypothesis</i>
    <i>-- after rewriting with `Finset.sum_range_succ`:</i>
    <i>--   ⊢ 2 * (∑ x ∈ Finset.range (k + 1), x + (k + 1)) = (k + 1) * (k + 1 + 1)</i>
    <i>-- after rewriting with `mul_add`:</i>
    <i>--   ⊢ 2 * ∑ x ∈ Finset.range (k + 1), x + 2 * (k + 1) = (k + 1) * (k + 1 + 1)</i>
    <i>-- after rewriting with `gauss k`:</i>
    <i>--   ⊢ k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1)</i>
    ring
    <i>-- ✓ goal closed</i>
</pre>

<sub>**Uses from Mathlib:** [`rfl`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343 "rfl {α : Sort u} {a : α} : a = a"), [`Finset.sum_range_succ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L559 "Finset.sum_range_succ {M : Type u_4} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ∑ x ∈ Finset.range (n + 1), f x = ∑ x ∈ Finset.range n, f x + f n"), [`mul_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L91 "mul_add {R : Type v} [Mul R] [Add R] [LeftDistribClass R] (a b c : R) : a * (b + c) = a * b + a * c")</sub>

**Reading the code.**

* **`∑ i ∈ Finset.range (n + 1), i`** is notation for $`\sum_{i=0}^{n} i`$. Read it as
  "the sum, over `i` in `range (n + 1)`, of `i`". The comma ends the binder, and
  everything after it is the summand. It is not a tuple. It is shorthand for the function
  call

      Finset.sum (Finset.range (n + 1)) (fun i => i)

  that is, a finite set and a function to add up over it. In Haskell it would be
  `sum (map (\i -> i) [0..n])`. `Finset.range m` is the finite set
  $`\{0, 1, \dots, m-1\}`$, so `range (n + 1)` is $`\{0, \dots, n\}`$. Libraries can define
  binder notation like this. You will also see `∏ i ∈ s, f i`, `⋃ i, s i`, and
  `∫ x in a..b, f x`.
* **The outer parentheses** in `2 * (…)` only group.
* **The `| 0` and `| k + 1` cases** pattern-match on the natural number, exactly as a
  recursive Haskell function would. In the `0` case both sides compute to `0`, so `rfl`
  works.
* **`by`** switches from writing a term to writing a tactic script (§3).
* **`rw [e₁, e₂, e₃]`** takes a list of equations: each `eᵢ` is a proof of some
  `a = b`, and `gauss k` is one too. It rewrites the goal with each equation in turn,
  as the goal comments show. `rw` does not prove the goal; it *replaces* it with an
  equivalent one. Given `h : a = b`, a proof of `P[b]` yields a proof of `P[a]`, so
  proving the new goal proves the old. You are reasoning backwards: "it suffices to
  show…".
  * `Finset.sum_range_succ` splits off the last term:
    $`\sum_{i<m+1} f(i) = \sum_{i<m} f(i) + f(m)`$.
  * `mul_add` distributes the `2`.
  * `gauss k` replaces $`2\sum_{i \le k} i`$ with $`k(k+1)`$. This is a recursive call, so
    it *is* the inductive hypothesis. Lean checks that the recursion terminates
    (`k < k + 1`).
* **`ring`** proves the identity left in the last comment:
  $`k(k+1) + 2(k+1) = (k+1)(k+2)`$. Both sides expand to $`k^2 + 3k + 2`$. `ring` is a
  decision procedure for commutative rings: it normalises both sides to a canonical
  polynomial and compares them. It is not trusted, though. Like every tactic, it *builds
  a proof term* from the ring axioms, and Lean's small kernel checks that term. A tactic
  can fail, but it cannot get a false proof past the kernel.

<sub>[↑ contents](#contents)</sub>

<a id="3-tactics-writing-proofs-interactively"></a>

## 3. Tactics: writing proofs interactively

Writing proof terms by hand gets impractical fast. After `by`, you write a **tactic
script** instead: a metaprogram that builds the term for you.

**The goal state.** At every point of a tactic proof, Lean holds:

* a **context**: the named hypotheses and variables available, written `name : type`;
* one or more **goals**: what is left to prove, written after `⊢`.

```
x : ℝ               ← context: named, typed facts
hsq : x ^ 2 = 4
hpos : 0 < x
⊢ x = 2             ← goal
```

For a Haskell programmer: a tactic block is like a `do` block in a state monad whose
state is the list of open goals. Each goal carries its context, which every tactic can
read, like a `Reader` environment. Each tactic transforms the state:
* `intro` and `have` add to the context;
* `rw` and `simp` change the goal;
* `rcases` splits one goal into several;
* `linarith` and `ring` close goals.

Newlines (or `;`) sequence tactics, as in `do`-notation. `t₁ <;> t₂` runs `t₂` on *every*
goal that `t₁` produces. The proof is finished when no goals remain.

This mirrors how a mathematician writes. "We must show $`x = 2`$. We know $`x^2 = 4`$
and $`x > 0`$…" is a goal and a context. The catch is that the state is **invisible in the
source text**. An editor shows it in a side panel (VS Code with the Lean 4 extension, or
<https://live.lean-lang.org>), and this book prints it as comments under each tactic.
Only *new* hypotheses are printed, so each comment shows what that step changed.

The tactics you will meet most often:

| tactic | what it does |
|---|---|
| `intro x` | prove `∀ x, …` or `A → …` by introducing `x` |
| `exact t` | close the goal with the term `t` |
| `apply f` | reduce the goal to `f`'s hypotheses |
| `rw [h]` | rewrite with an equation `h : a = b` |
| `simp` | simplify with Mathlib's library of simplification lemmas |
| `ring`, `linarith`, `nlinarith`, `positivity` | decide algebra and inequality goals |
| `grind` | general automation (congruence closure, case splits, arithmetic) |
| `calc` | a chain of `=`/`≤`/`<` steps, as on paper |
| `have h : P := …` | an intermediate lemma: Lang's "First we show…" |
| `obtain ⟨x, hx⟩ := h` | unpack an `∃` or `∧` |
| `by_contra h` | proof by contradiction |
| `exact?`, `apply?` | **search** Mathlib for a lemma that closes the goal |

Here is a small proof written the way a textbook would write it:

If $`x^2 = 4`$ and $`x > 0`$ then $`x = 2`$.

<pre>
<b>example</b> (<span title="x : ℝ">x</span> : ℝ) (<span title="hsq : x ^ 2 = 4">hsq</span> : <span title="x : ℝ">x</span> ^ 2 = 4) (<span title="hpos : 0 &lt; x">hpos</span> : 0 &lt; <span title="x : ℝ">x</span>) : <span title="x : ℝ">x</span> = 2 := <b>by</b>
  <i>-- x : ℝ</i>
  <i>-- hsq : x ^ 2 = 4</i>
  <i>-- hpos : 0 &lt; x</i>
  <i>-- ⊢ x = 2</i>
  <b>have</b> <span title="factored : (x - 2) * (x + 2) = 0">factored</span> : (<span title="x : ℝ">x</span> - 2) * (<span title="x : ℝ">x</span> + 2) = 0 := <b>by</b> ring_nf; linarith only [<span title="hsq : x ^ 2 = 4">hsq</span>]
  <i>-- factored : (x - 2) * (x + 2) = 0</i>
  <i>-- ⊢ x = 2</i>
  rcases <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L293" title="mul_eq_zero {M₀ : Type u_1} [MulZeroClass M₀] [NoZeroDivisors M₀] {a b : M₀} : a * b = 0 ↔ a = 0 ∨ b = 0">mul_eq_zero</a>.mp <span title="factored : (x - 2) * (x + 2) = 0">factored</span> <b>with</b> <span title="h : x - 2 = 0">h</span> | <span title="h : x + 2 = 0">h</span>
  <i>-- case inl</i>
  <i>-- h : x - 2 = 0</i>
  <i>-- ⊢ x = 2</i>
  <i>--</i>
  <i>-- case inr</i>
  <i>-- h : x + 2 = 0</i>
  <i>-- ⊢ x = 2</i>
  · linarith only [<span title="h : x - 2 = 0">h</span>]          <i>-- x - 2 = 0 gives x = 2</i>
    <i>-- ✓ goal closed</i>
  · linarith only [<span title="h : x + 2 = 0">h</span>, <span title="hpos : 0 &lt; x">hpos</span>]    <i>-- x + 2 = 0 contradicts x &gt; 0</i>
    <i>-- ✓ goal closed</i>
</pre>

**Reading the code.**

* **Where do `hsq` and `hpos` get used?** Nothing is passed on a stack. They sit in the
  context, and tactics such as `linarith` search the *whole* context for useful
  facts. Normally you would just write `linarith`. Here we write `linarith only […]` so
  you can see exactly which hypotheses each step needs. `hpos` is needed only in the
  second case, where $`x = -2`$ contradicts $`x > 0`$.
* **`have factored : … := by ring_nf; linarith only [hsq]`** proves and names an
  intermediate fact, which then appears in the context. `;` runs tactics in sequence.
  `ring_nf` turns the goal into the normal form $`-4 + x^2 = 0`$, and `linarith` closes
  it using `hsq`.
* **`mul_eq_zero`** is the lemma `a * b = 0 ↔ a = 0 ∨ b = 0`. **`.mp`** ("modus ponens")
  takes the left-to-right direction of an `↔`, and `.mpr` takes the other. So
  `mul_eq_zero.mp factored : x - 2 = 0 ∨ x + 2 = 0`.
* **`rcases … with h | h`** splits the `∨` into two goals, each with its own hypothesis
  `h`. This is the `.inl` / `.inr` match from §1, in tactic form.
* **`·`** (a middle dot, typed `\.`; an ASCII `.` also works) focuses on the first
  remaining goal. The tactics under it must close that goal completely. The two bullets
  handle `case inl` and `case inr` in turn. Do not confuse it with `.inl`: a dot with
  no space after it, as in `.inl`, is part of a *name*.
* **If we had factored as $`(x+2)(x-2)`$,** the two cases would swap order: `h : x + 2 = 0`
  first. With plain `linarith` the proof works unchanged. With the `only […]` lists you
  would swap the lists.
* **Automation.** The whole proof is one line, `by nlinarith`: `linarith` extended
  with products of hypotheses. `grind` *fails* here, because it is weak on nonlinear real
  arithmetic. Part of learning Lean is learning which tool fits which goal.
* **`--`** starts a line comment.

<sub>[↑ contents](#contents)</sub>

<a id="4-typeclasses-and-the-algebraic-hierarchy"></a>

## 4. Typeclasses and the algebraic hierarchy

Lean's typeclasses work like Haskell's, but Mathlib uses them to encode Bourbaki's
*structures*. There is a large hierarchy: `Monoid`, `Group`, `Ring`, `CommRing`,
`Field`, `TopologicalSpace`, `MetricSpace`, `NormedField`, `NormedSpace`,
`CompleteSpace`, … linked by `extends`. A theorem asks for exactly the structure it
needs, in square brackets, and then applies to every instance.

<a id="decl-diff-of-squares"></a>

Stated once, for every commutative ring.

<pre>
<b>theorem</b> <a href="#decl-diff-of-squares" title="Primer.diff_of_squares {R : Type u_1} [CommRing R] (a b : R) : a ^ 2 - b ^ 2 = (a + b) * (a - b)">diff_of_squares</a> {<span title="R : Type u_1">R</span> : Type*} [<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L413" title="CommRing (α : Type u) : Type u">CommRing</a> <span title="R : Type u_1">R</span>] (<span title="a : R">a</span> <span title="b : R">b</span> : <span title="R : Type u_1">R</span>) :
    <span title="a : R">a</span> ^ 2 - <span title="b : R">b</span> ^ 2 = (<span title="a : R">a</span> + <span title="b : R">b</span>) * (<span title="a : R">a</span> - <span title="b : R">b</span>) := <b>by</b> ring

<b>example</b> (<span title="z : ℂ">z</span> <span title="w : ℂ">w</span> : ℂ) : <span title="z : ℂ">z</span> ^ 2 - <span title="w : ℂ">w</span> ^ 2 = (<span title="z : ℂ">z</span> + <span title="w : ℂ">w</span>) * (<span title="z : ℂ">z</span> - <span title="w : ℂ">w</span>) := <a href="#decl-diff-of-squares" title="Primer.diff_of_squares {R : Type u_1} [CommRing R] (a b : R) : a ^ 2 - b ^ 2 = (a + b) * (a - b)">diff_of_squares</a> <span title="z : ℂ">z</span> <span title="w : ℂ">w</span>
<b>example</b> (<span title="a : ZMod 7">a</span> <span title="b : ZMod 7">b</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/Defs.lean#L138" title="ZMod : ℕ → Type">ZMod</a> 7) : <span title="a : ZMod 7">a</span> ^ 2 - <span title="b : ZMod 7">b</span> ^ 2 = (<span title="a : ZMod 7">a</span> + <span title="b : ZMod 7">b</span>) * (<span title="a : ZMod 7">a</span> - <span title="b : ZMod 7">b</span>) := <a href="#decl-diff-of-squares" title="Primer.diff_of_squares {R : Type u_1} [CommRing R] (a b : R) : a ^ 2 - b ^ 2 = (a + b) * (a - b)">diff_of_squares</a> <span title="a : ZMod 7">a</span> <span title="b : ZMod 7">b</span>
<b>example</b> (<span title="A : ℚ[X]">A</span> <span title="B : ℚ[X]">B</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L69" title="Polynomial (R : Type u_1) [Semiring R] : Type u_1">Polynomial</a> ℚ) : <span title="A : ℚ[X]">A</span> ^ 2 - <span title="B : ℚ[X]">B</span> ^ 2 = (<span title="A : ℚ[X]">A</span> + <span title="B : ℚ[X]">B</span>) * (<span title="A : ℚ[X]">A</span> - <span title="B : ℚ[X]">B</span>) := <a href="#decl-diff-of-squares" title="Primer.diff_of_squares {R : Type u_1} [CommRing R] (a b : R) : a ^ 2 - b ^ 2 = (a + b) * (a - b)">diff_of_squares</a> <span title="A : ℚ[X]">A</span> <span title="B : ℚ[X]">B</span>
</pre>

**Reading the code.**

* **`{R : Type*}`** is an *implicit* argument: Lean infers `R` from the types of `a` and
  `b`. `Type*` means "a type in any universe". Universes are Lean's stratification that
  avoids Russell-style paradoxes, and you can mostly ignore them.
* **`[CommRing R]`** is an *instance* argument, Haskell's `CommRing r =>` constraint.
  Lean finds it by typeclass search at each use.
* **`diff_of_squares z w`** passes only the explicit arguments. Lean fills in
  `R := ℂ` and finds the `CommRing ℂ` instance in Mathlib. A theorem is a function, and
  applying it to arguments specialises it. `ZMod 7` is $`\mathbb Z/7\mathbb Z`$.

This has a big consequence for reading Mathlib. **Theorems are stated in maximal
generality.** Liouville's theorem is not about `ℂ → ℂ`. It is about
`f : E → F` for any complex normed spaces `E` and `F` (with `F` complete). Lang's
version is the special case `E = F = ℂ`, which is why so many of our "bridge" files
start by specialising a Mathlib statement.

<sub>[↑ contents](#contents)</sub>

<a id="5-coercions"></a>

## 5. Coercions: $`\mathbb N \subset \mathbb Z \subset \mathbb Q \subset \mathbb R \subset \mathbb C`$

On paper, $`\mathbb N \subset \mathbb R`$. In Lean, `ℕ` and `ℝ` are different types, and
`(n : ℝ)` means "the image of `n` under the canonical map `ℕ → ℝ`". Lean inserts these
casts automatically and displays them as `↑n`. The tactics `push_cast`, `norm_cast` and
`exact_mod_cast` move casts around so you rarely have to think about them.

<pre>
<b>example</b> (<span title="n : ℕ">n</span> : ℕ) (<span title="h : 3 ≤ n">h</span> : 3 ≤ <span title="n : ℕ">n</span>) : (3 : ℝ) ≤ <span title="n : ℕ">n</span> := <b>by</b> exact_mod_cast <span title="h : 3 ≤ n">h</span>

<b>example</b> (<span title="a : ℕ">a</span> <span title="b : ℕ">b</span> : ℕ) : ((<span title="a : ℕ">a</span> + <span title="b : ℕ">b</span> : ℕ) : ℂ) = (<span title="a : ℕ">a</span> : ℂ) + (<span title="b : ℕ">b</span> : ℂ) := <b>by</b> push_cast; rfl
                                                                <i>-- ⊢ ↑a + ↑b = ↑a + ↑b</i>
</pre>

**Reading the code.**

* **`(3 : ℝ)`** is a type ascription, like Haskell's `(3 :: Double)`. As in Haskell,
  numerals are overloaded.
* **`exact_mod_cast h`.** `h` says `3 ≤ n` in `ℕ`, and the goal says the same thing
  after casting to `ℝ`. The tactic normalises the casts on both and matches them up.
* **`((a + b : ℕ) : ℂ)`** adds in `ℕ` and then casts the result; the right-hand side casts
  first and then adds. `push_cast` pushes casts inward,
  turning $`\uparrow(a+b)`$ into $`\uparrow a + \uparrow b`$, after which the two sides are
  identical and `rfl` closes the goal.

<sub>[↑ contents](#contents)</sub>

<a id="6-total-functions-and-junk-values"></a>

## 6. Total functions and junk values

Every Lean function is total. So what is $`1/0`$? Mathlib's answer: **it is $`0`$**. Likewise
$`\sqrt{-1} = 0`$ in `ℝ`, and natural-number subtraction truncates: $`3 - 5 = 0`$.

<pre>
<b>example</b> : (1 : ℝ) / 0 = 0 := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Basic.lean#L400" title="div_zero {G₀ : Type u_2} [GroupWithZero G₀] (a : G₀) : a / 0 = 0">div_zero</a> 1
<b>example</b> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L111" title="Real.sqrt (x : ℝ) : ℝ">Real.sqrt</a> (-1) = 0 := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L141" title="Real.sqrt_eq_zero_of_nonpos {x : ℝ} (h : x ≤ 0) : √x = 0">Real.sqrt_eq_zero_of_nonpos</a> (<b>by</b> norm_num)
<b>example</b> : (3 : ℕ) - 5 = 0 := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
</pre>

**Reading the code.**

* **A lemma is a function.** `div_zero : ∀ a, a / 0 = 0`, so `div_zero 1` is its
  instance at `a = 1`.
* **`Real.sqrt_eq_zero_of_nonpos`** needs a proof that `-1 ≤ 0`. `(by norm_num)` proves
  it on the spot: `by` can appear anywhere a term is expected.
* **`(3 : ℕ) - 5 = 0`** holds by computation, so `rfl` works.

This is not a cheat. The hypothesis moves from the *definition* to the *theorems*: you
cannot cancel a division without proving the denominator is nonzero.

<pre>
<b>example</b> (<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ) (<span title="hb : b ≠ 0">hb</span> : <span title="b : ℝ">b</span> ≠ 0) : <span title="a : ℝ">a</span> / <span title="b : ℝ">b</span> * <span title="b : ℝ">b</span> = <span title="a : ℝ">a</span> := <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Units/Basic.lean#L339" title="div_mul_cancel₀ {G₀ : Type u_3} [GroupWithZero G₀] {b : G₀} (a : G₀) (h : b ≠ 0) : a / b * b = a">div_mul_cancel₀</a> <span title="a : ℝ">a</span> <span title="hb : b ≠ 0">hb</span>
</pre>

**Reading the code.** Hypotheses are arguments too. Passing `hb` is how you supply
`b ≠ 0`. The `₀` suffix is Mathlib's convention for the version of a lemma that needs a
"nonzero" side condition.

For complex analysis, the important junk values are `deriv f z`, which is `0` where
`f` is not differentiable, and integrals, which are `0` where the integrand is not
integrable. So a lemma about `deriv` almost always carries a differentiability
hypothesis. When you translate Lang, check that hypothesis is there.

<pre>
<b>example</b> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L153" title="deriv {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : 𝕜 → F) (x : 𝕜) : F">deriv</a> (<b>fun</b> <span title="x : ℝ">x</span> : ℝ =&gt; |<span title="x : ℝ">x</span>|) 0 = 0 := <b>by</b>
  <i>-- ⊢ deriv (fun x =&gt; |x|) 0 = 0</i>
  apply <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L239" title="deriv_zero_of_not_differentiableAt {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : 𝕜 → F} {x : 𝕜} (h : ¬DifferentiableAt 𝕜 f x) : deriv f x = 0">deriv_zero_of_not_differentiableAt</a>
  <i>-- ⊢ ¬DifferentiableAt ℝ (fun x =&gt; |x|) 0</i>
  exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Abs.lean#L188" title="not_differentiableAt_abs_zero : ¬DifferentiableAt ℝ abs 0">not_differentiableAt_abs_zero</a>
  <i>-- ✓ goal closed</i>
</pre>

**Reading the code.** `apply` uses the lemma "not differentiable ⇒ `deriv` is `0`" and
leaves its hypothesis as the new goal, `¬ DifferentiableAt ℝ (fun x => |x|) 0`. `exact`
closes that goal with a Mathlib lemma.

<sub>[↑ contents](#contents)</sub>

<a id="7-sets-subtypes-and-structures"></a>

## 7. Sets, subtypes and structures

A set of `α`s is just a predicate: `Set α` is defined as `α → Prop`, and membership in
`{x | P x}` *is* `P x`. A
*subtype* `{x : α // p x}` packages an element with a proof about it. That is how you get
"the type of points of the unit disc".

Structures are records. Lang defines $`\mathbb C`$ as $`\mathbb R^2`$ with a special
multiplication, and so does Mathlib: `ℂ` is the structure `Complex` with fields
`re : ℝ` and `im : ℝ`.

<pre>
<b>example</b> (<span title="P : ℂ → Prop">P</span> : ℂ → Prop) (<span title="z : ℂ">z</span> : ℂ) : <span title="z : ℂ">z</span> ∈ {<span title="w : ℂ">w</span> | <span title="P : ℂ → Prop">P</span> <span title="w : ℂ">w</span>} ↔ <span title="P : ℂ → Prop">P</span> <span title="z : ℂ">z</span> := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Core.lean#L1028" title="Iff.rfl {a : Prop} : a ↔ a">Iff.rfl</a>

<b>example</b> (<span title="z : ℂ">z</span> : ℂ) : <span title="z : ℂ">z</span> ∈ <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L369" title="Metric.ball {α : Type u} [PseudoMetricSpace α] (x : α) (ε : ℝ) : Set α">Metric.ball</a> (0 : ℂ) 1 ↔ ‖<span title="z : ℂ">z</span>‖ &lt; 1 := <b>by</b> simp

<b>example</b> : (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L35" title="Complex.mk (re im : ℝ) : ℂ">⟨3, 4⟩</a> : ℂ).re = 3 := <a href="https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean#L343" title="rfl {α : Sort u} {a : α} : a = a">rfl</a>
</pre>

**Reading the code.**

* **`{w | P w}`** is set-builder notation. **`Iff.rfl`** is `rfl` for `↔`: both sides
  unfold to the same proposition.
* **`Metric.ball (0 : ℂ) 1`** is the open ball $`\{z : \lvert z - 0\rvert < 1\}`$. `simp`
  unfolds the membership and simplifies `‖z - 0‖` to `‖z‖`.
* **`(⟨3, 4⟩ : ℂ)`** is the anonymous constructor again, building `Complex.mk 3 4`, which
  is $`3 + 4i`$. **`.re`** projects out a field, like a Haskell record accessor.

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

<pre>
<b>example</b> (<span title="f : ℂ → ℂ">f</span> : ℂ → ℂ) (<span title="U : Set ℂ">U</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47" title="Set (α : Type u) : Type u">Set</a> ℂ) (<span title="hf : DifferentiableOn ℂ f U">hf</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Defs.lean#L166" title="DifferentiableOn (𝕜 : Type u_1) [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : E → F) (s : Set E) : Prop">DifferentiableOn</a> ℂ <span title="f : ℂ → ℂ">f</span> <span title="U : Set ℂ">U</span>) (<span title="hU : IsOpen U">hU</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Basic.lean#L93" title="IsOpen {X : Type u} [TopologicalSpace X] : Set X → Prop">IsOpen</a> <span title="U : Set ℂ">U</span>) :
    <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean#L119" title="AnalyticOnNhd (𝕜 : Type u_1) {E : Type u_2} {F : Type u_3} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) (s : Set E) : Prop">AnalyticOnNhd</a> ℂ <span title="f : ℂ → ℂ">f</span> <span title="U : Set ℂ">U</span> :=
  <span title="hf : DifferentiableOn ℂ f U">hf</span>.analyticOnNhd <span title="hU : IsOpen U">hU</span>
</pre>

**Reading the code.** `hf.analyticOnNhd hU` uses *dot notation*. Since
`hf : DifferentiableOn ℂ f U`, it means `DifferentiableOn.analyticOnNhd hf hU`, a Mathlib
lemma applied to our two hypotheses. §10 says more.

<sub>[↑ contents](#contents)</sub>

<a id="8-filters-how-mathlib-says-limit"></a>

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

<pre>
<b>example</b> (<span title="f : ℝ → ℝ">f</span> : ℝ → ℝ) (<span title="a : ℝ">a</span> <span title="b : ℝ">b</span> : ℝ) :
    <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Defs.lean#L415" title="Filter.Tendsto {α : Type u_1} {β : Type u_2} (f : α → β) (l₁ : Filter α) (l₂ : Filter β) : Prop">Tendsto</a> <span title="f : ℝ → ℝ">f</span> (𝓝 <span title="a : ℝ">a</span>) (𝓝 <span title="b : ℝ">b</span>) ↔ ∀ <span title="ε : ℝ">ε</span> &gt; 0, ∃ <span title="δ : ℝ">δ</span> &gt; 0, ∀ <span title="x : ℝ">x</span>, <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L104" title="Dist.dist {α : Type u_3} [self : Dist α] : α → α → ℝ">dist</a> <span title="x : ℝ">x</span> <span title="a : ℝ">a</span> &lt; <span title="δ : ℝ">δ</span> → <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L104" title="Dist.dist {α : Type u_3} [self : Dist α] : α → α → ℝ">dist</a> (<span title="f : ℝ → ℝ">f</span> <span title="x : ℝ">x</span>) <span title="b : ℝ">b</span> &lt; <span title="ε : ℝ">ε</span> :=
  <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L870" title="Metric.tendsto_nhds_nhds {α : Type u} {β : Type v} [PseudoMetricSpace α] [PseudoMetricSpace β] {f : α → β} {a : α} {b : β} : Tendsto f (𝓝 a) (𝓝 b) ↔ ∀ ε &gt; 0, ∃ δ &gt; 0, ∀ ⦃x : α⦄, dist x a &lt; δ → dist (f x) b &lt; ε">Metric.tendsto_nhds_nhds</a>

<b>example</b> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Defs.lean#L415" title="Filter.Tendsto {α : Type u_1} {β : Type u_2} (f : α → β) (l₁ : Filter α) (l₂ : Filter β) : Prop">Tendsto</a> (<b>fun</b> <span title="n : ℕ">n</span> : ℕ =&gt; 1 / (<span title="n : ℕ">n</span> : ℝ)) <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/AtTopBot/Defs.lean#L40" title="Filter.atTop {α : Type u_2} [Preorder α] : Filter α">atTop</a> (𝓝 0) :=
  <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Basic.lean#L57" title="tendsto_one_div_atTop_nhds_zero_nat {𝕜 : Type u_4} [DivisionSemiring 𝕜] [CharZero 𝕜] [TopologicalSpace 𝕜] [ContinuousSMul ℚ≥0 𝕜] : Tendsto (fun n =&gt; 1 / ↑n) atTop (𝓝 0)">tendsto_one_div_atTop_nhds_zero_nat</a>
</pre>

**Reading the code.**

* **`∀ ε > 0, …`** is shorthand for `∀ ε, ε > 0 → …`, and **`∃ δ > 0, …`** for
  `∃ δ, δ > 0 ∧ …`.
* **The proofs** are just names of Mathlib lemmas whose statements match exactly.
* **`𝓝`** is notation for `nhds`, available because of `open Topology` at the top of the
  file.
* **`fun n : ℕ => 1 / (n : ℝ)`** is the sequence $`1/n`$. The cast is needed because
  division in `ℕ` would round down.

A companion notion: `∀ᶠ x in l, P x` ("eventually, for $`x`$ along $`l`$, $`P(x)`$") means
$`\{x \mid P(x)\}`$ is $`l`$-large. "For all $`z`$ sufficiently close to $`z_0`$" is
`∀ᶠ z in 𝓝 z₀, …`, and Lang uses that phrase constantly.

(For Haskell readers: `Filter` is a monad, and `Tendsto` is monotonicity of `map`.)

<sub>[↑ contents](#contents)</sub>

<a id="9-classical-logic-noncomputable-and-axioms"></a>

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

<sub>[↑ contents](#contents)</sub>

<a id="10-reading-real-mathlib-the-fundamental-theorem-of-algebra"></a>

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

<a id="decl-fta"></a>

**Fundamental Theorem of Algebra.** A non-constant complex polynomial has a root.

*Proof (Lang).* Suppose $`f`$ has no root. Then $`g = 1/f`$ is entire. Since
$`|f(z)| \to \infty`$ as $`|z| \to \infty`$, we get $`g(z) \to 0`$, so $`g`$ is bounded and by
Liouville's theorem constant, hence $`g \equiv 0`$. But $`g(z) = 1/f(z)`$ is never $`0`$.

<pre>
<b>theorem</b> <a href="#decl-fta" title="Primer.fta (f : ℂ[X]) (hf : 0 &lt; f.degree) : ∃ z, f.IsRoot z">fta</a> (<span title="f : ℂ[X]">f</span> : ℂ[X]) (<span title="hf : 0 &lt; f.degree">hf</span> : 0 &lt; <span title="f : ℂ[X]">f</span>.degree) : ∃ <span title="z : ℂ">z</span> : ℂ, <span title="f : ℂ[X]">f</span>.IsRoot <span title="z : ℂ">z</span> := <b>by</b>
  <i>-- f : ℂ[X]</i>
  <i>-- hf : 0 &lt; f.degree</i>
  <i>-- ⊢ ∃ z, f.IsRoot z</i>
  <i>-- Suppose `f` has no root. (`by_contra!` also pushes the negation inside the `∃`.)</i>
  by_contra! <span title="no_root : ∀ (z : ℂ), ¬f.IsRoot z">no_root</span>
  <i>-- no_root : ∀ (z : ℂ), ¬f.IsRoot z</i>
  <i>-- ⊢ False</i>
  <i>-- Then `g = 1/f` is entire.</i>
  <b>have</b> <span title="g_entire : Differentiable ℂ fun z =&gt; (eval z f)⁻¹">g_entire</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Defs.lean#L171" title="Differentiable (𝕜 : Type u_1) [NontriviallyNormedField 𝕜] {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : E → F) : Prop">Differentiable</a> ℂ (<b>fun</b> <span title="z : ℂ">z</span> =&gt; (<span title="f : ℂ[X]">f</span>.eval <span title="z : ℂ">z</span>)⁻¹) :=
    <span title="f : ℂ[X]">f</span>.differentiable.inv <span title="no_root : ∀ (z : ℂ), ¬f.IsRoot z">no_root</span>
  <i>-- g_entire : Differentiable ℂ fun z =&gt; (eval z f)⁻¹</i>
  <i>-- ⊢ False</i>
  <i>-- `|f(z)| → ∞` as `|z| → ∞` ("cobounded" = complements of bounded sets).</i>
  <b>have</b> <span title="f_large : Tendsto (fun z =&gt; ‖eval z f‖) (Bornology.cobounded ℂ) atTop">f_large</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Defs.lean#L415" title="Filter.Tendsto {α : Type u_1} {β : Type u_2} (f : α → β) (l₁ : Filter α) (l₂ : Filter β) : Prop">Tendsto</a> (<b>fun</b> <span title="z : ℂ">z</span> =&gt; ‖<span title="f : ℂ[X]">f</span>.eval <span title="z : ℂ">z</span>‖) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Bornology/Basic.lean#L54" title="Bornology.cobounded (α : Type u_4) [self : Bornology α] : Filter α">Bornology.cobounded</a> ℂ) <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/AtTopBot/Defs.lean#L40" title="Filter.atTop {α : Type u_2} [Preorder α] : Filter α">atTop</a> :=
    <span title="f : ℂ[X]">f</span>.tendsto_norm_atTop <span title="hf : 0 &lt; f.degree">hf</span> <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Bounded.lean#L51" title="tendsto_norm_cobounded_atTop {E : Type u_2} [SeminormedAddGroup E] : Tendsto norm (Bornology.cobounded E) atTop">tendsto_norm_cobounded_atTop</a>
  <i>-- f_large : Tendsto (fun z =&gt; ‖eval z f‖) (Bornology.cobounded ℂ) atTop</i>
  <i>-- ⊢ False</i>
  <i>-- Hence `g(z) → 0` as `|z| → ∞`.</i>
  <b>have</b> <span title="g_small : Tendsto (fun z =&gt; (eval z f)⁻¹) (cocompact ℂ) (𝓝 0)">g_small</span> : <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Defs.lean#L415" title="Filter.Tendsto {α : Type u_1} {β : Type u_2} (f : α → β) (l₁ : Filter α) (l₂ : Filter β) : Prop">Tendsto</a> (<b>fun</b> <span title="z : ℂ">z</span> =&gt; (<span title="f : ℂ[X]">f</span>.eval <span title="z : ℂ">z</span>)⁻¹) (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Filter.lean#L356" title="Filter.cocompact (X : Type u_1) [TopologicalSpace X] : Filter X">cocompact</a> ℂ) (𝓝 0) := <b>by</b>
    rw [← <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Bounded.lean#L615" title="Metric.cobounded_eq_cocompact {α : Type u} [PseudoMetricSpace α] [ProperSpace α] : Bornology.cobounded α = cocompact α">Metric.cobounded_eq_cocompact</a>]
    <i>-- ⊢ Tendsto (fun z =&gt; (eval z f)⁻¹) (Bornology.cobounded ℂ) (𝓝 0)</i>
    exact <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Field/Lemmas.lean#L90" title="Filter.tendsto_inv₀_cobounded {α : Type u_1} [NormedDivisionRing α] : Tendsto Inv.inv (Bornology.cobounded α) (𝓝 0)">tendsto_inv₀_cobounded</a>.comp (<a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Bounded.lean#L46" title="tendsto_norm_atTop_iff_cobounded {α : Type u_1} {E : Type u_2} [SeminormedAddGroup E] {f : α → E} {l : Filter α} : Tendsto (fun x =&gt; ‖f x‖) l atTop ↔ Tendsto f l (Bornology.cobounded E)">tendsto_norm_atTop_iff_cobounded</a>.mp <span title="f_large : Tendsto (fun z =&gt; ‖eval z f‖) (Bornology.cobounded ℂ) atTop">f_large</span>)
  <i>-- g_small : Tendsto (fun z =&gt; (eval z f)⁻¹) (cocompact ℂ) (𝓝 0)</i>
  <i>-- ⊢ False</i>
  <i>-- Liouville: an entire function with a limit at ∞ is constant, equal to that limit.</i>
  <b>have</b> <span title="g_zero : ∀ (z : ℂ), (eval z f)⁻¹ = 0">g_zero</span> : ∀ <span title="z : ℂ">z</span>, (<span title="f : ℂ[X]">f</span>.eval <span title="z : ℂ">z</span>)⁻¹ = 0 := <b>fun</b> <span title="z : ℂ">z</span> =&gt;
    <span title="g_entire : Differentiable ℂ fun z =&gt; (eval z f)⁻¹">g_entire</span>.apply_eq_of_tendsto_cocompact <span title="z : ℂ">z</span> <span title="g_small : Tendsto (fun z =&gt; (eval z f)⁻¹) (cocompact ℂ) (𝓝 0)">g_small</span>
  <i>-- g_zero : ∀ (z : ℂ), (eval z f)⁻¹ = 0</i>
  <i>-- ⊢ False</i>
  <i>-- But `1/f(0) = 0` forces `f(0) = 0`, contradicting `no_root`.</i>
  exact <span title="no_root : ∀ (z : ℂ), ¬f.IsRoot z">no_root</span> 0 (<b>by</b> simpa using <span title="g_zero : ∀ (z : ℂ), (eval z f)⁻¹ = 0">g_zero</span> 0)
  <i>-- ✓ goal closed</i>
</pre>

<sub>**Uses from Mathlib:** [`tendsto_norm_cobounded_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Bounded.lean#L51 "tendsto_norm_cobounded_atTop {E : Type u_2} [SeminormedAddGroup E] : Tendsto norm (Bornology.cobounded E) atTop"), [`Metric.cobounded_eq_cocompact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Bounded.lean#L615 "Metric.cobounded_eq_cocompact {α : Type u} [PseudoMetricSpace α] [ProperSpace α] : Bornology.cobounded α = cocompact α"), [`Filter.tendsto_inv₀_cobounded`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Field/Lemmas.lean#L90 "Filter.tendsto_inv₀_cobounded {α : Type u_1} [NormedDivisionRing α] : Tendsto Inv.inv (Bornology.cobounded α) (𝓝 0)"), [`tendsto_norm_atTop_iff_cobounded`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Bounded.lean#L46 "tendsto_norm_atTop_iff_cobounded {α : Type u_1} {E : Type u_2} [SeminormedAddGroup E] {f : α → E} {l : Filter α} : Tendsto (fun x => ‖f x‖) l atTop ↔ Tendsto f l (Bornology.cobounded E)")</sub>

**Reading the code.**

* **`ℂ[X]`** is notation for `Polynomial ℂ` (from `open Polynomial`), and `f.eval z` is
  $`f(z)`$.
* **`⁻¹`** is the multiplicative inverse; recall from §6 that $`0^{-1} = 0`$.
* **`by_contra! no_root`** assumes the negation of the goal and calls it `no_root`. The `!`
  also simplifies `¬∃ z, f.IsRoot z` to `∀ z, ¬ f.IsRoot z`.
* **`fun z => …`** in `g_zero` proves a `∀`, which is a function (§2).
* **`simpa using e`** simplifies both the goal and `e`, then closes the goal with `e`.
  Here `(f.eval 0)⁻¹ = 0` simplifies to `f.eval 0 = 0`, which is what `f.IsRoot 0`
  means.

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

<sub>[↑ contents](#contents)</sub>

<a id="11-finding-your-way-around-mathlib"></a>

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

<sub>[↑ contents](#contents)</sub>

<a id="12-what-all-of-mathematics-looks-like-as-a-codebase"></a>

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

<pre>
<b>end</b> Nancago.Primer

<b>end</b>
</pre>

<sub>[↑ contents](#contents)</sub>

---
*Source: [`Nancago/Primer.lean`](../Nancago/Primer.lean), checked by Lean. Comments under tactic lines show the goal state Lean computed there.*
