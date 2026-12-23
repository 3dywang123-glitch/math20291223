import Lax219221.PointSets
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Infsep

/-!
---
title: Dense sets with few holes
type: theorem
---
The *spread* of a finite point set is the ratio of the largest and the smallest distance between two
of its points. The spread of a set of $n$ points is at least of the order of magnitude $\sqrt n$, and
sets with spread at most $\alpha\sqrt n$ are called $\alpha$-dense.

For every $\alpha>\sqrt{2\sqrt3/\pi}=1.05\dots$ there is a number $C$ such that for all sufficiently large $n$ there
is a set of $n$ points in general position with spread at most $\alpha\sqrt n$ which has at most $Cn^2$ $k$-holes
for every $k\ge3$ and no $k$-holes with $k\ge7$. The set consists of points of a perturbed hexagonal lattice in
a disc.

This shows that the quadratic lower bounds for the numbers of $5$-holes and $6$-holes of dense sets, which
are proved in the submission lax-363997, have the right order of magnitude.
-/

namespace Lax219221.DenseSets

open Lax219221.PointSets

/-- The diameter of a point set: the largest distance between two of its points. -/
noncomputable def diam (Q : Finset Plane) : ℝ :=
  Metric.diam (Q : Set Plane)

/-- The smallest distance between two different points of a point set. -/
noncomputable def minDist (Q : Finset Plane) : ℝ :=
  Set.infsep (Q : Set Plane)

/-- The spread of a point set. -/
noncomputable def spread (Q : Finset Plane) : ℝ :=
  diam Q / minDist Q

/-- Dense sets with at most `C n²` `k`-holes for every `k` and without `k`-holes for `k ≥ 7`. -/
axiom exists_dense {α : ℝ} (hα : √(2 * √3 / Real.pi) < α) : ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N,
  ∃ P : Finset Plane, GeneralPosition P ∧ P.card = n ∧ spread P ≤ α * √n ∧
    (∀ k, 3 ≤ k → (numHoles k P : ℝ) ≤ C * (n : ℝ) ^ 2) ∧ ∀ k, 7 ≤ k → numHoles k P = 0

end Lax219221.DenseSets
