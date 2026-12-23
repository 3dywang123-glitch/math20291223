import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
---
title: Signatures and the functions F, F' and H
type: definition
---
A *signature* is a sequence $\tau=(\tau_0,\tau_1,\dots)$ of functions
$\tau_l:\mathbb Z\to\{-1,1\}$ with
$$\tau_l(i+2^l)=-\tau_l(i)\qquad(i\in\mathbb Z,\ l\ge0).$$
So $\tau_l$ has the period $2^{l+1}$ and can be prescribed arbitrarily on $\{0,\dots,2^l-1\}$. The
simplest example is $\tau_l(i)=(-1)^{b_l(i)}$, where $b_l(i)$ is the $l$-th binary digit of $i$.

A signature and a small number $\delta>0$ define three functions on $\mathbb Z$,
$$F_\tau=\sum_{j\ge0}\delta^j(2\tau_{2j}+\tau_{2j+1}),\qquad
F'_\tau=\tau_0+\sum_{j\ge1}\delta^j(2\tau_{2j-1}+\tau_{2j}),\qquad
H_\tau=\sum_{l\ge0}\delta^l\tau_l.$$
The graph of $H_\tau$ is a Horton set, in which every binary level lives on its own scale. In
$F_\tau$ the levels are merged in the pairs $(0,1),(2,3),\dots$, and in $F'_\tau$ level $0$ stays
alone and the pairs are $(1,2),(3,4),\dots$.

For $x\in\mathbb Z$ and $a=2^r(2n+1)$ the functions $\tau^{x,a}_l(i)=\tau_{r+l}(x+ia)$ form again a
signature, which describes the restriction of the functions to the progression $x+a\mathbb Z$.

In the formal text the three types of functions are called `F`, `G` (for $F'$) and `H`.
-/

namespace Lax219221.Signatures

/-- A signature: signs `τ_l(i)` with `τ_l(i + 2^l) = -τ_l(i)`. -/
structure Signature where
  /-- The sign `τ_l(i)`. -/
  s : ℕ → ℤ → ℤ
  /-- The values are `1` and `-1`. -/
  sign : ∀ l i, s l i = 1 ∨ s l i = -1
  /-- The values at `i` and `i + 2^l` have different signs. -/
  anti : ∀ l i, s l (i + 2 ^ l) = -s l i

namespace Signature

variable (τ : Signature)

/-- `τ_l` has the period `2^(l+1)`. -/
theorem period (l : ℕ) (i : ℤ) : τ.s l (i + 2 ^ (l + 1)) = τ.s l i := by
  have h : i + 2 ^ (l + 1) = i + 2 ^ l + 2 ^ l := by rw [pow_succ]; ring
  rw [h, τ.anti, τ.anti, neg_neg]

/-- A multiple of `2^(l+1)` does not change the sign `τ_l`. -/
theorem even_mul (l : ℕ) (i n : ℤ) : τ.s l (i + 2 ^ (l + 1) * n) = τ.s l i := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← τ.period l (i + 2 ^ (l + 1) * n)]; congr 1; ring
  | pred n ih =>
    rw [← ih, ← τ.period l (i + 2 ^ (l + 1) * (-n - 1))]; congr 1; ring

/-- An odd multiple of `2^l` changes the sign `τ_l`. -/
theorem odd_mul (l : ℕ) (i n : ℤ) : τ.s l (i + 2 ^ l * (2 * n + 1)) = -τ.s l i := by
  have h : i + 2 ^ l * (2 * n + 1) = i + 2 ^ l + 2 ^ (l + 1) * n := by rw [pow_succ]; ring
  rw [h, τ.even_mul, τ.anti]

/-- The signature `τ^{x,a}`, where `a = 2^r (2 n + 1)`: its signs are `τ_{r+l}(x + i a)`. -/
def restrict (x : ℤ) (r : ℕ) (n : ℤ) : Signature where
  s l i := τ.s (r + l) (x + i * (2 ^ r * (2 * n + 1)))
  sign l i := τ.sign _ _
  anti l i := by
    have h : x + (i + 2 ^ l) * (2 ^ r * (2 * n + 1))
        = x + i * (2 ^ r * (2 * n + 1)) + 2 ^ (r + l) * (2 * n + 1) := by
      rw [pow_add]; ring
    rw [h, τ.odd_mul]

/-- The signature `-τ`. -/
def neg : Signature where
  s l i := -τ.s l i
  sign l i := by rcases τ.sign l i with h | h <;> simp [h]
  anti l i := by rw [τ.anti]

end Signature

/-- The three types of functions: `F_τ`, `F'_τ` (here `G`) and `H_τ`. -/
inductive Kind
  /-- The type `F`: the levels are merged in the pairs `(0,1), (2,3), …` -/
  | F
  /-- The type `F'`: level `0` is alone, and the pairs are `(1,2), (3,4), …` -/
  | G
  /-- The type `H`: no levels are merged. -/
  | H
  deriving DecidableEq

/-- The type of the restriction of a function to a parity class. -/
def Kind.next : Kind → Kind
  | .F => .G
  | .G => .F
  | .H => .H

/-- The coefficient of `δ^n` in the function of the given type. -/
def coeff (τ : Signature) : Kind → ℕ → ℤ → ℤ
  | .F, n, i => 2 * τ.s (2 * n) i + τ.s (2 * n + 1) i
  | .G, 0, i => τ.s 0 i
  | .G, n + 1, i => 2 * τ.s (2 * n + 1) i + τ.s (2 * n + 2) i
  | .H, n, i => τ.s n i

/-- The function `F_τ`, `F'_τ` or `H_τ` with the parameter `δ`. -/
noncomputable def fn (K : Kind) (τ : Signature) (δ : ℝ) (i : ℤ) : ℝ :=
  ∑' n, δ ^ n * (coeff τ K n i : ℝ)

end Lax219221.Signatures
