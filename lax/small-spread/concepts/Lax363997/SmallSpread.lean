import Lax363997.HereditaryPatterns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
---
title: Hereditary patterns in sets of small spread
type: theorem
---
Let $\mathcal L$ be a hereditary pattern of type $(g,h)$ and let $P$ be a set of $n$ points with
spread $\Delta$. Then
$$|\mathcal L(P)|\ \ge\ h\,\frac{\lfloor n/g\rfloor^4}{4\pi^2\,n\,\Delta^2}.$$
The bound holds already for the number of members whose diameter is larger than
$\lfloor n/g\rfloor^2\operatorname{diam}(P)/(4\pi n\Delta^2)$. A simpler bound, which is weaker if $n/\Delta$ is
large, is $|\mathcal L(P)|\ge\frac{2h}\pi\lfloor n/g\rfloor^2/\Delta$.
-/

namespace Lax363997.SmallSpread

open Lax363997.PointSets Lax363997.HereditaryPatterns Real

/-- `|𝓛(P)| ≥ h ⌊n / g⌋⁴ / (4 π² n Δ²)`, where `n = |P|` and `Δ` is the spread of `P`. -/
axiom card_ge (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    h * ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
      ((𝓛.family P).card : ℝ)

/-- The same bound holds if only the members of diameter larger than `⌊n / g⌋² diam P / (4 π n Δ²)` are
counted. -/
axiom card_long_ge (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    h * ((P.card / g : ℕ) : ℝ) ^ 4 / (4 * π ^ 2 * P.card * spread P ^ 2) ≤
      (((𝓛.family P).filter fun L =>
        ((P.card / g : ℕ) : ℝ) ^ 2 * diam P / (4 * π * P.card * spread P ^ 2) < diam L).card : ℝ)

/-- `|𝓛(P)| ≥ (2 h / π) ⌊n / g⌋² / Δ`. -/
axiom card_ge_div_spread (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) :
    2 * h / π * ((P.card / g : ℕ) : ℝ) ^ 2 / spread P ≤ ((𝓛.family P).card : ℝ)

end Lax363997.SmallSpread
