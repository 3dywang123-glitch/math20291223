import Lax363997.HereditaryPatterns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
---
title: Stability under adding points
type: proposition
---
Let $\mathcal L$ be a hereditary pattern of type $(g,h)$, let $P$ be a point set and $K$ a convex set. Suppose
that $P\cap K$ is the disjoint union of a set $Q$ of $N\ge4g$ points with spread $\Delta$ and a set $Z$ of at most
$N/(2g)$ points. Then
$$|\mathcal L(P)|\ \ge\ \frac{h}{1024\pi^2g^4}\cdot\frac{N^3}{\Delta^2}.$$
So a quadratic number of holes in a dense set cannot be destroyed by adding a few points.
-/

namespace Lax363997.AddedPoints

open Lax363997.PointSets Lax363997.HereditaryPatterns Real

/-- If `P ∩ K` is the disjoint union of `Q` and `Z`, where `K` is convex, `|Q| ≥ 4 g` and `|Z| ≤ |Q| / (2 g)`,
then `|𝓛(P)| ≥ h |Q|³ / (1024 π² g⁴ Δ²)`, where `Δ` is the spread of `Q`. -/
axiom card_ge (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P Q Z : Finset Plane} (hP : GeneralPosition P) {K : Set Plane} (hK : Convex ℝ K)
    (hPK : (P : Set Plane) ∩ K = (Q : Set Plane) ∪ (Z : Set Plane)) (hQZ : Disjoint Q Z)
    (hQ : 4 * g ≤ Q.card) (hZ : (Z.card : ℝ) ≤ Q.card / (2 * g)) :
    h * (Q.card : ℝ) ^ 3 / (1024 * π ^ 2 * g ^ 4 * spread Q ^ 2) ≤ (𝓛.family P).card

end Lax363997.AddedPoints
