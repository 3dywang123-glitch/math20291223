import Lax363997.PointSets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
---
title: Many 5-holes and 6-holes in sets of small spread
type: theorem
---
Let $P$ be a set of $n$ points in general position with spread $\Delta$. Then
$$X_5(P)\ \ge\ \frac{\lfloor n/10\rfloor^4}{4\pi^2\,n\,\Delta^2}\qquad\text{and}\qquad
X_6(P)\ \ge\ \frac{\lfloor n/30\rfloor^4}{4\pi^2\,n\,\Delta^2}.$$
If $n\ge30$, both bounds are at least $c_0n^3/\Delta^2$ for an absolute constant $c_0>0$.
-/

namespace Lax363997.ManyHoles

open Lax363997.PointSets Real

/-- `X₅(P) ≥ ⌊n / 10⌋⁴ / (4 π² n Δ²)`. The quotient `P.card / 10` of natural numbers is rounded down. -/
axiom five_holes {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 5 P

/-- `X₆(P) ≥ ⌊n / 30⌋⁴ / (4 π² n Δ²)`. The quotient `P.card / 30` of natural numbers is rounded down. -/
axiom six_holes {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 30 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numHoles 6 P

end Lax363997.ManyHoles
