import Lax363997.HereditaryPatterns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
---
title: Sets with few holes have many small holes
type: proposition
---
Let $\mathcal L$ be a hereditary pattern of type $(g,1)$, let $P$ be a set of $n\ge g$ points,
$m=\lfloor n/g\rfloor$ and $X=|\mathcal L(P)|$. Then $\mathcal L(P)$ contains at least $m/2$ pairwise disjoint sets of
diameter at most $2\pi X\operatorname{diam}(P)/m^2$.
-/

namespace Lax363997.FewMembers

open Lax363997.PointSets Lax363997.HereditaryPatterns Real

/-- There is a subfamily `S` of `𝓛(P)` which consists of at least `m / 2` pairwise disjoint sets of
diameter at most `2 π |𝓛(P)| diam P / m²`, where `m = ⌊|P| / g⌋`. -/
axiom exists_small_members (𝓛 : HereditaryPattern) {g : ℕ} (h𝓛 : 𝓛.IsOfType g 1)
    {P : Finset Plane} (hP : GeneralPosition P) (hgP : g ≤ P.card) :
    ∃ S ⊆ 𝓛.family P, (S : Set (Finset Plane)).PairwiseDisjoint id ∧
      ((P.card / g : ℕ) : ℝ) / 2 ≤ S.card ∧
      ∀ L ∈ S, diam L ≤ 2 * π * (𝓛.family P).card * diam P / ((P.card / g : ℕ) : ℝ) ^ 2

end Lax363997.FewMembers
