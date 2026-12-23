import Lax363997.PointSets

/-!
---
title: Ten points in general position have a 5-hole
type: theorem
---
Every set of $10$ points in general position has a $5$-hole. This theorem is due to
H. Harborth (1978).
-/

namespace Lax363997.EmptyPentagon

open Lax363997.PointSets

/-- Every set of ten points in general position has a `5`-hole. -/
axiom exists_five_hole {Q : Finset Plane} (hQ : GeneralPosition Q) (h10 : Q.card = 10) :
    ∃ H, IsHole 5 Q H

end Lax363997.EmptyPentagon
