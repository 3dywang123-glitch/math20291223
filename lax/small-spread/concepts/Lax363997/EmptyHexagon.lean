import Lax363997.PointSets

/-!
---
title: Thirty points in general position have a 6-hole
type: theorem
---
Every set of $30$ points in general position has a $6$-hole. This theorem is due to
M. J. H. Heule and M. Scheucher (2024). That all sufficiently large sets have a $6$-hole was shown before by
T. Gerken and by C. M. Nicolás.
-/

namespace Lax363997.EmptyHexagon

open Lax363997.PointSets

/-- Every set of thirty points in general position has a `6`-hole. -/
axiom exists_six_hole {Q : Finset Plane} (hQ : GeneralPosition Q) (h30 : Q.card = 30) :
    ∃ H, IsHole 6 Q H

end Lax363997.EmptyHexagon
