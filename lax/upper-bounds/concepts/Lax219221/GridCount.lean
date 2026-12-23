import Lax219221.Constants
import Lax219221.PerturbedGrid

/-!
---
title: The number of holes of a perturbed grid
type: theorem
---
For every $\eta>0$ and every sufficiently large $K$ there are a signature $\tau$ and a number $E$ with the
following property. For every $L$ there is a signature $\tau'$ such that the perturbed grid $P$ with $K$ columns
and $L$ rows which belongs to $\tau$ and $\tau'$ satisfies
$$X_k(P)\le(c_k+\eta)(KL)^2+E\,L+184\,K L^2\qquad(k=3,4,5,6).$$
If $K$ is large and $L$ is large in terms of $K$, then the last two terms are small in comparison with $(KL)^2$.
Hence the number of $k$-holes of a set of $n=KL$ points can be as small as $(c_k+o(1))n^2$, for $k=3,4,5,6$ at the
same time.

The signature $\tau$ is found by averaging. The number of columns is kept fixed in order to avoid the
question of the uniform distribution of the pairs of lattice vectors with determinant $1$.
-/

namespace Lax219221.GridCount

open Lax219221.PointSets Lax219221.Signatures Lax219221.PerturbedGrid Lax219221.Constants

/-- The number of holes of a perturbed grid with `K` columns and `L` rows. -/
axiom numHoles_le {η : ℝ} (hη : 0 < η) : ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ (τ : Signature) (E : ℝ), 0 ≤ E ∧
  ∀ L : ℕ, ∃ τ' : Signature, ForSmall fun δ ε ε' => ∀ k, 3 ≤ k → k ≤ 6 →
    (numHoles k (points K L τ τ' δ ε ε') : ℝ) ≤
      (c k + η) * ((K : ℝ) * L) ^ 2 + E * L + 184 * K * (L : ℝ) ^ 2

end Lax219221.GridCount
