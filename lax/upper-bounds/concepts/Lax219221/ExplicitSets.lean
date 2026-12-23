import Lax219221.Constants
import Lax219221.PerturbedGrid

/-!
---
title: The number of holes of the explicit sets
type: theorem
---
Let $\tau$ be any signature, and let $P_m$ be the perturbed $m\times m$ grid which consists of the points
$(x+\varepsilon'F_\tau(y),\,y+\varepsilon F_\tau(x))$, where $\delta$, $\varepsilon$, $\varepsilon'$ are sufficiently small. Then
$$X_k(P_m)=c_k\,m^4+o(m^4)\qquad(k=3,4,5,6)$$
for $m\to\infty$.

This statement has no formal proof in this submission. The proof in the paper uses the uniform
distribution of the pairs of lattice vectors with determinant $1$ modulo powers of $2$, which follows from
Weil's bound for Kloosterman sums. The upper bounds for the functions $h_k$ do not depend on it.
-/

namespace Lax219221.ExplicitSets

open Lax219221.PointSets Lax219221.Signatures Lax219221.PerturbedGrid Lax219221.Constants

/-- The number of `k`-holes of `P_m` is `c_k m⁴ + o(m⁴)`, for every signature. -/
axiom numHoles_asymptotic (τ : Signature) {k : ℕ} (h3 : 3 ≤ k) (h6 : k ≤ 6) {η : ℝ} (hη : 0 < η) :
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ForSmall fun δ ε ε' =>
    |(numHoles k (points m m τ τ δ ε ε') : ℝ) - c k * (m : ℝ) ^ 4| ≤ η * (m : ℝ) ^ 4

end Lax219221.ExplicitSets
