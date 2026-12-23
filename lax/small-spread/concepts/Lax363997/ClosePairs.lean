import Lax363997.PointSets

/-!
---
title: The reciprocal distances of close pairs
type: definition
---
For a point set $Q$ and a real number $\rho$ let
$$E_\rho(Q)=\sum\frac1{|pq|},$$
where the sum is over all unordered pairs of points $p,q\in Q$ with $0<|pq|\le\rho$.
-/

namespace Lax363997.ClosePairs

open Lax363997.PointSets

/-- The sum `E_ρ(Q)` of `1 / |pq|` over all unordered pairs of points `p, q` of `Q` with `0 < |pq| ≤ ρ`.
It is written as one half of the sum over all ordered pairs `(p, q)` with `p ≠ q` and `|pq| ≤ ρ`. -/
noncomputable def energy (ρ : ℝ) (Q : Finset Plane) : ℝ :=
  (∑ e ∈ Q.offDiag with dist e.1 e.2 ≤ ρ, 1 / dist e.1 e.2) / 2

end Lax363997.ClosePairs
