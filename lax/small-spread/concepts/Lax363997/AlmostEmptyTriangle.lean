import Lax363997.ColouredSets

/-!
---
title: Existence of a monochromatic triangle with few interior points
type: theorem
---
Let $c\ge2$, and let $s=c-2$ if $c\le3$ and $s=c-3$ if $c\ge4$. There is an integer $g$ such that every set
of $g$ points in general position, coloured with $c$ colours, determines a monochromatic triangle with at most $s$
interior points. For $c=2$ this is a consequence of Harborth's theorem on $5$-holes. For $c=3$ it is
due to D. Basu, K. Basu, B. B. Bhattacharya and S. Das (2016), for $c\ge4$ to J. Cravioto-Lagos,
A. C. González-Martínez, T. Sakai and J. Urrutia (2019).
-/

namespace Lax363997.AlmostEmptyTriangle

open Lax363997.PointSets Lax363997.ColouredSets

/-- For `c ≥ 2` there is a number `g` such that every set of `g` points coloured with `c` colours
determines a monochromatic triangle with at most `s(c)` interior points. -/
axiom exists_triangle (c : ℕ) (hc : 2 ≤ c) :
    ∃ g : ℕ, ∀ (χ : Plane → Fin c) (Q : Finset Plane), GeneralPosition Q → Q.card = g →
      0 < numTriangles χ (interiorPoints c) Q

end Lax363997.AlmostEmptyTriangle
