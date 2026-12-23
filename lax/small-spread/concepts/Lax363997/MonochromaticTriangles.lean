import Lax363997.ColouredSets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
---
title: Many monochromatic triangles with few interior points
type: theorem
---
Let $c\ge2$, and let $s=c-2$ if $c\le3$ and $s=c-3$ if $c\ge4$. There is an integer $g$, depending only on
$c$, such that every set of $n$ points in general position with spread $\Delta$, coloured with $c$ colours, determines
at least
$$\frac{\lfloor n/g\rfloor^4}{4\pi^2\,n\,\Delta^2}$$
monochromatic triangles with at most $s$ interior points. For $c=2$ one can take $g=10$, and the triangles
have no interior points.
-/

namespace Lax363997.MonochromaticTriangles

open Lax363997.PointSets Lax363997.ColouredSets Real

/-- Two colours: there are at least `⌊n / 10⌋⁴ / (4 π² n Δ²)` monochromatic triangles without interior
points. -/
axiom two_colours (χ : Plane → Fin 2) {P : Finset Plane} (hP : GeneralPosition P) :
    ((P.card / 10 : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤ numTriangles χ 0 P

/-- `c ≥ 2` colours: there are at least `⌊n / g⌋⁴ / (4 π² n Δ²)` monochromatic triangles with at most `s(c)`
interior points, where `g ≥ 2` depends only on `c`. -/
axiom many_triangles (c : ℕ) (hc : 2 ≤ c) :
    ∃ g : ℕ, 2 ≤ g ∧ ∀ (χ : Plane → Fin c) (P : Finset Plane), GeneralPosition P →
      ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
        numTriangles χ (interiorPoints c) P

end Lax363997.MonochromaticTriangles
