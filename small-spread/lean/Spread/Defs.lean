import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Definitions

This file contains every definition that is needed to read the statements of Theorems 1, 4, 5
and 9 and of Propositions 11, 12 and 13 of the paper *Many empty pentagons and hexagons in point
sets of small spread*. Nothing is proved here.

The patterns used in Theorem 3, Corollary 10 and Corollary 2 (b) are defined in the files
`Examples.lean` (`monochromatic`), `Further.lean` (`polygons`) and `Garcia.lean` (`generated₃`,
`generated₄`).
-/

namespace Spread

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A finite set `P` of points of the plane is in *general position*
if no three of its points lie on a line. -/
def GeneralPosition (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

/-- The diameter of a finite set of points: the largest distance between two of its points. -/
noncomputable def diam (Q : Finset Plane) : ℝ :=
  Metric.diam (Q : Set Plane)

/-- The smallest distance between two different points of a finite set. -/
noncomputable def minDist (Q : Finset Plane) : ℝ :=
  Set.infsep (Q : Set Plane)

/-- The *spread* of a finite set of points: the ratio of the largest and the smallest distance
between two of its points. -/
noncomputable def spread (Q : Finset Plane) : ℝ :=
  diam Q / minDist Q

/-- `H` is a *`k`-hole* of `P`: it consists of `k` points of `P` in convex position, and its
convex hull contains no other point of `P`. -/
def IsHole (k : ℕ) (P H : Finset Plane) : Prop :=
  H ⊆ P ∧ H.card = k ∧ ConvexIndependent ℝ (fun p : H => (p : Plane)) ∧
    ∀ p ∈ P, p ∈ convexHull ℝ (H : Set Plane) → p ∈ H

open Classical in
/-- `X_k(P)`: the number of `k`-holes of `P`. -/
noncomputable def numHoles (k : ℕ) (P : Finset Plane) : ℕ :=
  (P.powerset.filter (IsHole k P)).card

/-- A *hereditary pattern* `𝓛` assigns to every point set `Q` (finite, in general position)
a family `𝓛(Q)` of subsets of `Q`, each with at least two elements, in such a way that
`𝓛(P ∩ K) ⊆ 𝓛(P)` for every point set `P` and every convex set `K`. -/
structure HereditaryPattern where
  /-- The family `𝓛(Q)`. -/
  family : Finset Plane → Finset (Finset Plane)
  /-- The members of `𝓛(Q)` are subsets of `Q`. -/
  subset_of_mem : ∀ Q, GeneralPosition Q → ∀ L ∈ family Q, L ⊆ Q
  /-- Every member has at least two elements. -/
  two_le_card : ∀ Q, GeneralPosition Q → ∀ L ∈ family Q, 2 ≤ L.card
  /-- If `K` is convex and `P' = P ∩ K`, then `𝓛(P') ⊆ 𝓛(P)`. -/
  hereditary : ∀ P, GeneralPosition P → ∀ K : Set Plane, Convex ℝ K →
    ∀ P' : Finset Plane, (P' : Set Plane) = (P : Set Plane) ∩ K → family P' ⊆ family P

/-- For integers `g ≥ 2` and `h ≥ 1` the pattern `𝓛` is of *type* `(g, h)`
if `|𝓛(Q)| ≥ h` for all point sets `Q` with `g` points. -/
def HereditaryPattern.IsOfType (𝓛 : HereditaryPattern) (g h : ℕ) : Prop :=
  2 ≤ g ∧ 1 ≤ h ∧ ∀ Q, GeneralPosition Q → Q.card = g → h ≤ (𝓛.family Q).card

/-- `E_ρ(Q)`: the sum of `1 / |pq|` over all unordered pairs of points `p, q` of `Q`
with `0 < |pq| ≤ ρ`. It is written as one half of the sum over all ordered pairs `(p, q)`
with `p ≠ q` and `|pq| ≤ ρ`. -/
noncomputable def energy (ρ : ℝ) (Q : Finset Plane) : ℝ :=
  (∑ e ∈ Q.offDiag with dist e.1 e.2 ≤ ρ, 1 / dist e.1 e.2) / 2

end Spread
