import Lax363997.ClosePairs

/-!
---
title: Separated sets have few close pairs
type: lemma
---
Let $Q$ be a set of $N$ points with pairwise distances at least $1$. Then $E_\rho(Q)\le4N\rho$ for every
$\rho>0$.
-/

namespace Lax363997.Packing

open Lax363997.PointSets Lax363997.ClosePairs

/-- If the points of `Q` have pairwise distances at least `1`, then `E_ρ(Q) ≤ 4 |Q| ρ`. -/
axiom energy_le {Q : Finset Plane} (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → 1 ≤ dist p q) {ρ : ℝ} (hρ : 0 < ρ) :
    energy ρ Q ≤ 4 * Q.card * ρ

end Lax363997.Packing
