import Lax219221.OpenPairs
import Mathlib.Data.Int.Interval

/-!
---
title: Open-down caps
type: corollary
---
Let $f$ be one of the functions $F_\tau$, $F'_\tau$, $H_\tau$. An *open-down cap* is a sequence
$i_1<\dots<i_r$ of integers such that all pairs $i_\nu i_{\nu+1}$ are open down and each $i_\nu$ with
$1<\nu<r$ lies above $i_{\nu-1}i_{\nu+1}$.

The open-down caps with two elements are the pairs $(i,i+2^e)$ with $e\ge0$ and $i\in K_e$. Those with
three elements are the triples $(i,i+2^e,i+2^{e+1})$ with $e\ge0$ and $i\in K_{e+1}$. There are no open-down
caps with more than three elements. An interval of $2^\mu$ consecutive integers contains exactly
$2^{\mu+1}-\mu-2$ caps with two elements and $2^\mu-\mu-1$ caps with three elements.

In the formal text a cap is described by the set $S$ of its elements, and the condition is that
every integer between two elements of $S$ lies above this pair. For two and three elements this is the
same as the definition above.
-/

namespace Lax219221.Caps

open Lax219221.Signatures Lax219221.Position Lax219221.OpenPairs

/-- `S` is an open-down cap: every number between two elements of `S` lies above this pair. -/
def IsCap (K : Kind) (τ : Signature) (S : Set ℤ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → OpenDown K τ i j

/-- For three elements the conditions on consecutive elements are sufficient. -/
axiom isCap_three_iff {K : Kind} {τ : Signature} {i j k : ℤ} (h : i < j) (h' : j < k) :
    IsCap K τ {i, j, k} ↔ OpenDown K τ i j ∧ OpenDown K τ j k ∧ Above K τ i j k

/-- The caps with two elements. -/
axiom cap_two (K : Kind) (τ : Signature) {i j : ℤ} (h : i < j) :
    IsCap K τ {i, j} ↔ ∃ e : ℕ, j = i + 2 ^ e ∧ InK τ e i

/-- The caps with three elements. -/
axiom cap_three (K : Kind) (τ : Signature) {i j k : ℤ} (h : i < j) (h' : j < k) :
    IsCap K τ {i, j, k} ↔
      ∃ e : ℕ, j = i + 2 ^ e ∧ k = i + 2 ^ (e + 1) ∧ InK τ (e + 1) i

/-- There are no caps with more than three elements. Only the conditions on consecutive elements
are used. -/
axiom no_four {K : Kind} {τ : Signature} {i j k l : ℤ} (h1 : i < j) (h2 : j < k) (h3 : k < l)
    (o1 : OpenDown K τ i j) (o2 : OpenDown K τ j k) (o3 : OpenDown K τ k l)
    (a1 : Above K τ i j k) (a2 : Above K τ j k l) : False

open Classical in
/-- The number of caps with two elements in an interval of `2^μ` consecutive integers. -/
axiom card_caps_two (K : Kind) (τ : Signature) (c : ℤ) (μ : ℕ) :
    (((Finset.Ico c (c + 2 ^ μ)).powerset.filter fun S : Finset ℤ =>
      S.card = 2 ∧ IsCap K τ (S : Set ℤ)).card : ℤ) = 2 ^ (μ + 1) - μ - 2

open Classical in
/-- The number of caps with three elements in an interval of `2^μ` consecutive integers. -/
axiom card_caps_three (K : Kind) (τ : Signature) (c : ℤ) (μ : ℕ) :
    (((Finset.Ico c (c + 2 ^ μ)).powerset.filter fun S : Finset ℤ =>
      S.card = 3 ∧ IsCap K τ (S : Set ℤ)).card : ℤ) = 2 ^ μ - μ - 1

end Lax219221.Caps
