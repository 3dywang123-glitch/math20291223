import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.Infsep

/-!
---
title: Point sets, holes and spread
type: definition
---
A finite set of points of the Euclidean plane is in *general position* if no three of its points
lie on a line. A *$k$-hole* of a point set $P$ is a set of $k$ points of $P$ in convex position
whose convex hull contains no other point of $P$; the number of $k$-holes is denoted by $X_k(P)$.
The *spread* of a point set is the ratio of the largest and the smallest distance between two of its
points. A set of $n$ points is *$\alpha$-dense* if its spread is at most $\alpha\sqrt n$.
-/

namespace Lax363997.PointSets

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `P` is in general position: no three points of `P` lie on a line. -/
def GeneralPosition (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

/-- `H` is a `k`-hole of `P`: it consists of `k` points of `P` in convex position, and its convex
hull contains no other point of `P`. -/
def IsHole (k : ℕ) (P H : Finset Plane) : Prop :=
  H ⊆ P ∧ H.card = k ∧ ConvexIndependent ℝ (fun p : H => (p : Plane)) ∧
    ∀ p ∈ P, p ∈ convexHull ℝ (H : Set Plane) → p ∈ H

open Classical in
/-- The number `X_k(P)` of `k`-holes of `P`. -/
noncomputable def numHoles (k : ℕ) (P : Finset Plane) : ℕ :=
  (P.powerset.filter (IsHole k P)).card

/-- The diameter of a point set: the largest distance between two of its points. -/
noncomputable def diam (Q : Finset Plane) : ℝ :=
  Metric.diam (Q : Set Plane)

/-- The smallest distance between two different points of a point set. -/
noncomputable def minDist (Q : Finset Plane) : ℝ :=
  Set.infsep (Q : Set Plane)

/-- The spread of a point set. -/
noncomputable def spread (Q : Finset Plane) : ℝ :=
  diam Q / minDist Q

/-- A set of `n` points is `α`-dense if its spread is at most `α √n`. -/
def IsDense (α : ℝ) (P : Finset Plane) : Prop :=
  spread P ≤ α * √P.card

end Lax363997.PointSets
