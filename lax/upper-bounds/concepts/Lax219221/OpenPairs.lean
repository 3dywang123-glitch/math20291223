import Lax219221.Position

/-!
---
title: Open pairs
type: lemma
---
Let $f$ be one of the functions $F_\tau$, $F'_\tau$, $H_\tau$. A pair $i<j$ of integers is *open down* if
every $k$ with $i<k<j$ lies above $ij$, and *open up* if every such $k$ lies below $ij$. Let $K_0=\mathbb Z$ and
$$K_e=\{i\in\mathbb Z:\ \tau_0(i)=\tau_1(i)=\dots=\tau_{e-1}(i)=-1\}\qquad(e\ge1).$$

(a) The pair $i<j$ is open down if and only if $j-i=2^e$ for some $e\ge0$ and $i\in K_e$.

(b) Let $ij$ and $jk$ be open down, $j-i=2^e$ and $k-j=2^{e'}$. Then $j$ lies above $ik$ if and only if
$e=e'$ and $j\notin K_{e+1}$.

These statements are the same for the three types of functions.
-/

namespace Lax219221.OpenPairs

open Lax219221.Signatures Lax219221.Position

/-- `i` belongs to the class `K_e`. -/
def InK (τ : Signature) (e : ℕ) (i : ℤ) : Prop := ∀ l < e, τ.s l i = -1

/-- The pair `i < j` is open down: every number between lies above it. -/
def OpenDown (K : Kind) (τ : Signature) (i j : ℤ) : Prop := ∀ k, i < k → k < j → Above K τ i k j

/-- The pair `i < j` is open up: every number between lies below it. -/
def OpenUp (K : Kind) (τ : Signature) (i j : ℤ) : Prop := ∀ k, i < k → k < j → Below K τ i k j

/-- (a) The pairs which are open down. -/
axiom openDown_iff (K : Kind) (τ : Signature) {i j : ℤ} (hij : i < j) :
    OpenDown K τ i j ↔ ∃ e : ℕ, j - i = 2 ^ e ∧ InK τ e i

/-- (b) The position of the common element of two pairs which are open down. -/
axiom above_iff_of_open {K : Kind} {τ : Signature} {i j k : ℤ} {e e' : ℕ} (hi : j - i = 2 ^ e)
    (hk : k - j = 2 ^ e') (h1 : OpenDown K τ i j) (h2 : OpenDown K τ j k) :
    Above K τ i j k ↔ e = e' ∧ ¬InK τ (e + 1) j

end Lax219221.OpenPairs
