import Lax363997.ClosePairs
import Lax363997.HereditaryPatterns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
---
title: The number of members of large diameter
type: theorem
---
Let $\mathcal L$ be a hereditary pattern of type $(g,h)$, let $P$ be a set of $n$ points and
$m=\lfloor n/g\rfloor$. Let $Z\subseteq P$ be a set of $z<m$ points, possibly empty, and let
$Q=P\setminus Z$. Then for every $\rho>0$ the number of members $L\in\mathcal L(P)$ with
$L\subseteq Q$ and $\operatorname{diam}(L)>\rho$ is at least
$$h\rho\left(\frac{2(m-z)^2}{\pi\operatorname{diam}(Q)}-E_\rho(Q)\right).$$
-/

namespace Lax363997.LongMembers

open Lax363997.PointSets Lax363997.HereditaryPatterns Lax363997.ClosePairs Real

open Classical in
/-- The number of members `L ⊆ P \ Z` of `𝓛(P)` with diameter larger than `ρ` is at least
`h ρ (2 (m - |Z|)² / (π diam (P \ Z)) - E_ρ(P \ Z))`, where `m = ⌊|P| / g⌋`. -/
axiom card_long_ge (𝓛 : HereditaryPattern) {g h : ℕ} (h𝓛 : 𝓛.IsOfType g h)
    {P : Finset Plane} (hP : GeneralPosition P) {Z : Finset Plane} (hZP : Z ⊆ P)
    (hZ : Z.card < P.card / g) {ρ : ℝ} (hρ : 0 < ρ) :
    h * ρ * (2 * (((P.card / g : ℕ) : ℝ) - Z.card) ^ 2 / (π * diam (P \ Z)) - energy ρ (P \ Z)) ≤
      (((𝓛.family P).filter fun L => L ⊆ P \ Z ∧ ρ < diam L).card : ℝ)

end Lax363997.LongMembers
