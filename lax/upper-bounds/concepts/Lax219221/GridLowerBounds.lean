import Lax219221.PerturbedGrid

/-!
---
title: Lower bounds for perturbed square grids
type: theorem
---
A set $Q$ is a *small perturbation* of the $m\times m$ grid if it is in general position and is obtained from
$\{0,\dots,m-1\}^2$ by moving every point by less than $1/(10m)$. Every small perturbation $Q$ of the
$m\times m$ grid satisfies
$$X_3(Q)\ge(1.43-o(1))\,m^4,\qquad X_5(Q)\ge(0.43-o(1))\,m^4,\qquad X_6(Q)\ge(2\cdot10^{-5}-o(1))\,m^4.$$
So the constant in the upper bound for $h_3$ cannot be lowered below $1.43$ by other perturbations of
square grids.

This statement has no formal proof in this submission. The proof in the paper is computer-assisted: it
uses an enumeration of all signotopes of rank $3$ on at most $9$ elements.
-/

namespace Lax219221.GridLowerBounds

open Lax219221.PointSets Lax219221.LatticePolygons Lax219221.PerturbedGrid

/-- `Q` is a small perturbation of the `m × m` grid. -/
def IsSmallPerturbation (m : ℕ) (Q : Finset Plane) : Prop :=
  GeneralPosition Q ∧ ∃ π : ℤ × ℤ → Plane,
    (∀ A ∈ grid m m, dist (π A) (lp A) < 1 / (10 * (m : ℝ))) ∧ Q = (grid m m).image π

/-- The lower bounds for the numbers of `3`-holes, `5`-holes and `6`-holes. -/
axiom numHoles_ge {η : ℝ} (hη : 0 < η) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ Q : Finset Plane,
  IsSmallPerturbation m Q →
    (1.43 - η) * (m : ℝ) ^ 4 ≤ numHoles 3 Q ∧ (0.43 - η) * (m : ℝ) ^ 4 ≤ numHoles 5 Q ∧
      (2 / 10 ^ 5 - η) * (m : ℝ) ^ 4 ≤ numHoles 6 Q

end Lax219221.GridLowerBounds
