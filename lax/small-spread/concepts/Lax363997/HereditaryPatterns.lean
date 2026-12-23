import Lax363997.PointSets

/-!
---
title: Hereditary patterns
type: definition
---
A *point set* is a finite set of points of the plane in general position. A *hereditary pattern*
$\mathcal L$ assigns to every point set $Q$ a family $\mathcal L(Q)$ of subsets of $Q$, each with at
least two elements, in such a way that $\mathcal L(P\cap K)\subseteq\mathcal L(P)$ for every point
set $P$ and every convex set $K$. For integers $g\ge2$ and $h\ge1$ the pattern is of
*type* $(g,h)$ if $|\mathcal L(Q)|\ge h$ for all sets $Q$ of $g$ points.

For example, the $k$-holes of a point set form a hereditary pattern, because the convex hull of a
subset of $P\cap K$ is contained in $K$.
-/

namespace Lax363997.HereditaryPatterns

open Lax363997.PointSets

/-- A hereditary pattern. -/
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

/-- The pattern `𝓛` is of type `(g, h)`: every set of `g` points has at least `h` members. -/
def HereditaryPattern.IsOfType (𝓛 : HereditaryPattern) (g h : ℕ) : Prop :=
  2 ≤ g ∧ 1 ≤ h ∧ ∀ Q, GeneralPosition Q → Q.card = g → h ≤ (𝓛.family Q).card

end Lax363997.HereditaryPatterns
