import Lax363997.PointSets

/-!
---
title: Monochromatic triangles in coloured point sets
type: definition
---
The points of a point set $P$ are coloured. A triangle spanned by three points of $P$ is *monochromatic* if
its vertices have the same colour, and its *interior points* are the points of $P$, of whatever colour, which
lie in the triangle and are different from its vertices. A colouring is given as a function on the whole plane; only
its values on $P$ matter.
-/

namespace Lax363997.ColouredSets

open Lax363997.PointSets

open Classical in
/-- The number of monochromatic triangles with vertices in `P` and with at most `s` interior points. A
triangle is represented by the set `T` of its vertices. -/
noncomputable def numTriangles {C : Type*} (χ : Plane → C) (s : ℕ) (P : Finset Plane) : ℕ :=
  (P.powerset.filter fun T : Finset Plane => T.card = 3 ∧ (∀ x ∈ T, ∀ y ∈ T, χ x = χ y) ∧
    (P.filter fun p => p ∈ convexHull ℝ (T : Set Plane) ∧ p ∉ T).card ≤ s).card

/-- The number `s(c)` of interior points in the theorems on point sets with `c` colours: it is `c - 2` for
`c ≤ 3` and `c - 3` for `c ≥ 4`. -/
def interiorPoints (c : ℕ) : ℕ := if c ≤ 3 then c - 2 else c - 3

end Lax363997.ColouredSets
