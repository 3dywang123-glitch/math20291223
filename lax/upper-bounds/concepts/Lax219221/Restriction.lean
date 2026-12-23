import Lax219221.Position

/-!
---
title: Restriction to an arithmetic progression
type: lemma
---
Let $x$ be an integer and let $a=2^r(2n+1)$ with $r,n\ge0$. On the progression $x+a\mathbb Z$ the
function $F_\tau$ behaves like a function of the same family: if $k$ lies between $i$ and $j$, then the
position of $x+ka$ with respect to the pair $x+ia,\,x+ja$ for the function $F_\tau$ is the position of $k$
with respect to the pair $ij$ for the function with the signature $\tau^{x,a}$, which is of type $F$ if
$r$ is even and of type $F'$ if $r$ is odd. In the same way $F'_\tau$ is transformed into a function
of type $F'$ if $r$ is even and $F$ if $r$ is odd, and $H_\tau$ into a function of type $H$.
-/

namespace Lax219221.Restriction

open Lax219221.Signatures Lax219221.Position

/-- "Above" on the progression with the first element `x` and the difference `2^r (2 n + 1)`. -/
axiom above_line (K : Kind) (τ : Signature) (x : ℤ) (r : ℕ) {n : ℤ} (hn : 0 ≤ n) (i k j : ℤ) :
    Above K τ (x + i * (2 ^ r * (2 * n + 1))) (x + k * (2 ^ r * (2 * n + 1)))
      (x + j * (2 ^ r * (2 * n + 1))) ↔ Above (Kind.next^[r] K) (τ.restrict x r n) i k j

/-- "Below" on the progression with the first element `x` and the difference `2^r (2 n + 1)`. -/
axiom below_line (K : Kind) (τ : Signature) (x : ℤ) (r : ℕ) {n : ℤ} (hn : 0 ≤ n) (i k j : ℤ) :
    Below K τ (x + i * (2 ^ r * (2 * n + 1))) (x + k * (2 ^ r * (2 * n + 1)))
      (x + j * (2 ^ r * (2 * n + 1))) ↔ Below (Kind.next^[r] K) (τ.restrict x r n) i k j

end Lax219221.Restriction
