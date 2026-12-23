import Lax363997.HereditaryPatterns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
---
title: The weighted inequality for hereditary patterns
type: theorem
---
Let $\mathcal L$ be a hereditary pattern of type $(g,h)$, let $P$ be a set of $n$ points and
$m=\lfloor n/g\rfloor$. Then
$$\sum_{L\in\mathcal L(P)}\frac{\operatorname{diam}(P)}{\operatorname{diam}(L)}\ \ge\ \frac{2h}{\pi}\,m^2.$$
There is no assumption on the distances between the points.
-/

namespace Lax363997.WeightedInequality

open Lax363997.PointSets Lax363997.HereditaryPatterns Real

/-- The sum of `diam P / diam L` over all members `L` of `𝓛(P)` is at least `(2 h / π) ⌊n / g⌋²`.
The quotient `P.card / g` of natural numbers is rounded down. -/
axiom sum_diam_div_diam_ge (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    2 * h / π * ((P.card / g : ℕ) : ℝ) ^ 2 ≤ ∑ L ∈ 𝓛.family P, diam P / diam L

end Lax363997.WeightedInequality
